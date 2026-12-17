//! Behaviours of native programs (§13.5): `when`, `fork`, `join`, `par`.
//! With one thread they run on a FIFO queue after `main` returns (#534,
//! #566); otherwise on the lock-free pool (#561, #563).

use crate::apply::apply;
use crate::obj::*;
use crate::prog::*;
use crate::fiber::{Fiber, Left};
use crate::sched::{Pool, Ran, Worker};
use crate::word::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Arc, Mutex, OnceLock};

pub enum Beh {
    When(Vec<Arc<Cell>>, W),
    /// A future to fill, the function, and its arguments (`()` for `fork`;
    /// the arguments and the root capability for `main`, #610).
    Fork(Arc<Cell>, W, Vec<W>),
    /// Wakes a behaviour parked in `future.join` (#662): scheduled on the
    /// futures it waits for, so it runs once they are filled.
    Wake(Vec<Arc<Cell>>, Option<crate::fiber::Waker>),
}

// Words are shared between threads; ownership is tracked by counts.
unsafe impl Send for Beh {}

/// A behaviour and, once it has started, the fiber it runs on (#607).
pub struct Task {
    beh: Beh,
    fiber: Option<Box<Fiber>>,
}

impl Task {
    fn new(beh: Beh) -> Task {
        Task { beh, fiber: None }
    }

    /// Run until it finishes or waits. The task must not move while it has
    /// a fiber: the fiber refers to its behaviour.
    fn step(&mut self) -> Left {
        if self.fiber.is_none() {
            let b: *mut Beh = &mut self.beh;
            self.fiber = Some(Fiber::with(|b| run_in_place(unsafe { &mut *(b as *mut Beh) }), b as *mut ()));
        }
        let left = self.fiber.as_mut().map_or(Left::Done, |f| f.resume());
        if matches!(left, Left::Done) {
            if let Some(f) = self.fiber.take() {
                Fiber::retire(f);
            }
        }
        left
    }
}

pub struct NativeWorker;

impl Worker<Task> for NativeWorker {
    type Error = ();
    fn run(&mut self, t: &mut Task) -> Result<Ran, ()> {
        // The cells stay in the task until the scheduler has released them.
        Ok(match t.step() {
            Left::Done => Ran::Done,
            Left::Parked(register) => Ran::Parked(register),
        })
    }
}

static POOL: OnceLock<Arc<Pool<Task, ()>>> = OnceLock::new();
/// One thread (#566): the queue. A behaviour that has started and is waiting
/// lives on its fiber's stack, so the queue holds behaviours by value; one
/// that has started carries the cowns it holds.
enum Entry {
    New(Beh),
    Started(Box<Fiber>, Vec<usize>),
}

unsafe impl Send for Entry {}

static FIFO: Mutex<VecDeque<Entry>> = Mutex::new(VecDeque::new());

/// Behaviours that have waited and can go on (with the cowns they hold), and
/// how many are still waiting.
#[allow(clippy::type_complexity)]
static RESUMED: Mutex<(VecDeque<(Box<Fiber>, Vec<usize>)>, usize)> = Mutex::new((VecDeque::new(), 0));
static RESUMED_CV: std::sync::Condvar = std::sync::Condvar::new();
/// Behaviours parked or resumed and not yet run again (read without the lock).
static PARKED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// The body of a fiber that owns its behaviour: moved onto the fiber's stack
/// before the first switch back, so the queue's copy can be forgotten.
fn run_owned(b: *mut ()) {
    let mut beh = unsafe { std::ptr::read(b as *const Beh) };
    run_in_place(&mut beh);
}

/// A wake-up for a `join` whose futures aren't all filled yet must wait
/// (FIFO only).
fn waiting(e: &Entry) -> bool {
    matches!(e, Entry::New(Beh::Wake(futs, _)) if futs.iter().any(|x| *x.v.lock().unwrap() == UNSET))
}

/// The cowns a behaviour holds while it runs, by address.
fn cowns(e: &Entry) -> Vec<usize> {
    match e {
        Entry::New(Beh::When(cells, _)) => cells.iter().map(|c| Arc::as_ptr(c) as usize).collect(),
        Entry::New(_) => Vec::new(),
        Entry::Started(_, cs) => cs.clone(),
    }
}

/// The next behaviour that has finished waiting, waiting for one if `wait`;
/// None when nothing is waiting any more.
fn next_resumed(wait: bool) -> Option<Entry> {
    if !wait && PARKED.load(std::sync::atomic::Ordering::Acquire) == 0 {
        return None;
    }
    let mut r = RESUMED.lock().unwrap();
    loop {
        if let Some((f, cs)) = r.0.pop_front() {
            PARKED.fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
            return Some(Entry::Started(f, cs));
        }
        if r.1 == 0 || !wait {
            return None;
        }
        // Nothing to run until input comes: what was written goes out first.
        drop(r);
        crate::io::flush();
        r = RESUMED.lock().unwrap();
        if r.0.is_empty() && r.1 > 0 {
            r = RESUMED_CV.wait(r).unwrap();
        }
    }
}

/// Run the FIFO queue until it is empty and nothing waits (#534). A behaviour
/// that waits parks, keeping its cowns: a later behaviour on any of them is
/// held back until it finishes, and so is every later one on those (causal
/// order, §8.5). A behaviour that can go on goes to the back of the queue
/// (§13.8).
pub fn run_fifo(owner: u32) {
    let mut stalled = 0;
    // Cowns held by parked behaviours.
    let mut busy: HashMap<usize, usize> = HashMap::new();
    // Behaviours held back for those cowns, in order, with their cowns.
    let mut held_back: VecDeque<(Entry, Vec<usize>)> = VecDeque::new();
    loop {
        // The first held-back behaviour none of whose cowns is busy or wanted
        // by an earlier held-back one.
        let mut picked = None;
        let mut reserved: HashSet<usize> = HashSet::new();
        if !held_back.is_empty() {
            for (i, (_, cs)) in held_back.iter().enumerate() {
                if cs.iter().any(|c| busy.contains_key(c) || reserved.contains(c)) {
                    reserved.extend(cs.iter().copied());
                } else {
                    picked = Some(i);
                    break;
                }
            }
        }
        let e = match picked.and_then(|i| held_back.remove(i)) {
            Some((e, _)) => e,
            None => {
                let next = FIFO.lock().unwrap().pop_front();
                match next {
                    Some(e) => {
                        if matches!(e, Entry::New(Beh::When(..))) && !(busy.is_empty() && reserved.is_empty()) {
                            let cs = cowns(&e);
                            if cs.iter().any(|c| busy.contains_key(c) || reserved.contains(c)) {
                                held_back.push_back((e, cs));
                                continue;
                            }
                        }
                        e
                    }
                    // Nothing queued: wait for a parked behaviour, if there is one.
                    None => match next_resumed(true) {
                        Some(e) => e,
                        None => return,
                    },
                }
            }
        };
        if waiting(&e) {
            stalled += 1;
            let mut q = FIFO.lock().unwrap();
            if stalled > q.len() + 1 {
                drop(q);
                // Only a parked behaviour can still fill a future: wait for it.
                match next_resumed(true) {
                    Some(r) => {
                        let mut q = FIFO.lock().unwrap();
                        q.push_back(r);
                        q.push_back(e);
                        stalled = 0;
                    }
                    None => error(owner, "a `join` waits on a future that is never filled"),
                }
                continue;
            }
            q.push_back(e);
            continue;
        }
        stalled = 0;
        let cs = cowns(&e);
        let started = matches!(e, Entry::Started(..));
        let (fiber, left) = match e {
            Entry::New(beh) => {
                let mut beh = std::mem::ManuallyDrop::new(beh);
                let mut f = Fiber::with(run_owned, &mut *beh as *mut Beh as *mut ());
                let left = f.resume();
                (f, left)
            }
            Entry::Started(mut f, _) => {
                let left = f.resume();
                (f, left)
            }
        };
        match left {
            Left::Done => {
                if started {
                    for c in &cs {
                        if let Some(n) = busy.get_mut(c) {
                            *n -= 1;
                            if *n == 0 {
                                busy.remove(c);
                            }
                        }
                    }
                }
                Fiber::retire(fiber)
            }
            Left::Parked(register) => {
                if !started {
                    for c in &cs {
                        *busy.entry(*c).or_insert(0) += 1;
                    }
                }
                RESUMED.lock().unwrap().1 += 1;
                PARKED.fetch_add(1, std::sync::atomic::Ordering::AcqRel);
                let parked = SendFiber(fiber, cs);
                register(Box::new(move || {
                    let parked = parked;
                    let mut r = RESUMED.lock().unwrap();
                    r.1 -= 1;
                    r.0.push_back((parked.0, parked.1));
                    RESUMED_CV.notify_all();
                }));
            }
        }
        // Behaviours that have finished waiting go to the back of the queue.
        while let Some(r) = next_resumed(false) {
            FIFO.lock().unwrap().push_back(r);
        }
    }
}

struct SendFiber(Box<Fiber>, Vec<usize>);
unsafe impl Send for SendFiber {}

pub fn start_pool(threads: usize) {
    if threads > 1 {
        let _ = POOL.set(Pool::start(threads, || NativeWorker));
    }
}

fn pool() -> Option<&'static Arc<Pool<Task, ()>>> {
    POOL.get()
}

fn schedule(b: Beh) {
    match pool() {
        Some(p) => {
            let res: Vec<&crate::sched::Resource> = match &b {
                Beh::When(cs, _) => cs.iter().map(|c| &c.res).collect(),
                Beh::Fork(f, _, _) => vec![&f.res],
                Beh::Wake(fs, _) => fs.iter().map(|c| &c.res).collect(),
            };
            // The cells outlive the behaviour: it holds them.
            let res: Vec<&'static crate::sched::Resource> = res.into_iter().map(|r| unsafe { &*(r as *const _) }).collect();
            p.submit(&res, Task::new(b));
        }
        None => FIFO.lock().unwrap().push_back(Entry::New(b)),
    }
}

/// Run a behaviour on the pool, leaving its cells in it.
fn run_in_place(b: &mut Beh) {
    match b {
        Beh::When(cells, f) => {
            // The body, given the contents, is an action: run on the world,
            // it gives the new contents.
            let mut args: Vec<W> = cells.iter().map(|c| std::mem::replace(&mut *c.v.lock().unwrap(), ERASED)).collect();
            args.push(WORLD);
            let r = apply(std::mem::replace(f, ERASED), args);
            store_when(cells, r);
        }
        Beh::Fork(fut, f, args) => {
            let v = apply(std::mem::replace(f, ERASED), std::mem::take(args));
            *fut.v.lock().unwrap() = v;
        }
        Beh::Wake(_, wake) => {
            if let Some(w) = wake.take() {
                w();
            }
        }
    }
}

/// A future's value for a `join`: a new reference, the future keeping its
/// own, so a future joined twice gives both joins its value. (One holding a
/// resource is joined exactly once, #643 l; the reference the future keeps
/// is dropped with it.)
fn take_future(x: &Cell) -> W {
    let v = *x.v.lock().unwrap();
    if v == UNSET {
        ERASED
    } else {
        dup(v)
    }
}

fn store_when(cells: &[Arc<Cell>], r: W) {
    if cells.len() == 1 {
        *cells[0].v.lock().unwrap() = r;
    } else {
        if !is_kind(r, K_TUPLE) {
            bug("`when` body must return a tuple");
        }
        // The last cown's value is the rest of the tuple: `(a, (b, c))` is
        // stored flat (#673).
        let n = cells.len();
        for (i, c) in cells.iter().enumerate() {
            *c.v.lock().unwrap() = if i + 1 == n { ck_tuple_rest_owned(r, i) } else { dup(slot(r, i)) };
        }
        drop_w(r);
    }
}

pub fn finish_pool() {
    if let Some(p) = pool() {
        let _ = p.finish(&mut NativeWorker);
    }
}

fn cells_of(t: W, what: &str) -> Vec<Arc<Cell>> {
    let items: Vec<W> = if is_kind(t, K_TUPLE) { (0..nfields(t)).map(|i| slot(t, i)).collect() } else { vec![t] };
    items
        .into_iter()
        .map(|w| match obj(w) {
            Some(Obj::Cown(c)) if what == "cowns" => c.clone(),
            Some(Obj::Future(c)) if what == "futures" => c.clone(),
            _ => bug(&format!("expected {what}")),
        })
        .collect()
}

/// `when x = c, … using sched: f` (borrowed arguments). Its cowns are
/// distinct, which the prover proves (§8.5); `check` (not 0) where that
/// proof may rest on something assumed, an `admit` (§13.3), and there
/// naming one twice stops the program.
#[no_mangle]
pub extern "C" fn ck_when(cowns: W, f: W, owner: u64, check: u64) -> W {
    let cells = cells_of(cowns, "cowns");
    if check != 0 && cells.iter().enumerate().any(|(i, c)| cells[..i].iter().any(|d| Arc::ptr_eq(c, d))) {
        crate::prog::error(owner as u32, "`when` names the same cown twice");
    }
    schedule(Beh::When(cells, dup(f)));
    UNIT
}

/// `main` as the program's first behaviour (#610): its waits park it like
/// any behaviour's. The future it fills holds its result.
pub fn start_main(main: W, args: Vec<W>) -> W {
    let fut = new_cell(UNSET);
    schedule(Beh::Fork(fut.clone(), main, args));
    new_obj(Obj::Future(fut))
}

/// `future.fork sched act` (#658): a behaviour running the action `act`.
pub(crate) fn ck_fork(act: W) -> W {
    let fut = new_cell(UNSET);
    schedule(Beh::Fork(fut.clone(), dup(act), vec![WORLD]));
    new_obj(Obj::Future(fut))
}

/// `future.join x` (#662): the values of a future or a flat tuple of
/// futures, parking the behaviour until they are all filled. A future joined
/// twice gives both joins its value (`take_future`). Borrows `x`.
pub(crate) fn join_values(x: W) -> W {
    let cells = cells_of(x, "futures");
    if cells.iter().any(|c| *c.v.lock().unwrap() == UNSET) {
        let cs = cells.clone();
        if crate::fiber::on_fiber() {
            crate::fiber::park(Box::new(move |wake| schedule(Beh::Wake(cs, Some(wake)))));
        } else {
            // A component of `par` on a thread of its own (#562): no fiber to
            // park, so the thread waits until a behaviour scheduled on the
            // futures runs, which is once they are all filled. Behaviours run
            // on the pool's workers, never on this thread, so this ends.
            if pool().is_none() {
                bug("`join` outside a behaviour, on a future not yet filled");
            }
            let done = Arc::new((Mutex::new(false), std::sync::Condvar::new()));
            let d = done.clone();
            schedule(Beh::Wake(
                cs,
                Some(Box::new(move || {
                    *d.0.lock().unwrap() = true;
                    d.1.notify_one();
                })),
            ));
            let mut filled = done.0.lock().unwrap();
            while !*filled {
                filled = done.1.wait(filled).unwrap();
            }
        }
    }
    let vals: Vec<W> = cells.iter().map(|c| take_future(c)).collect();
    if is_kind(x, K_TUPLE) {
        // The values' tuple, flat: the last may be a tuple itself (#673).
        crate::ops::ck_tuple_flat(new_tuple(&vals))
    } else {
        vals[0]
    }
}

struct Send2(W);
unsafe impl Send for Send2 {}

/// `par (e1, …, en)` (#562): `thunks` are closures taking `()`; they are
/// consumed. Components run on threads while the pool has room. The result
/// is flat: the last component may be a tuple itself (#673).
#[no_mangle]
/// # Safety
/// Called by native code with valid pointers (#569).
pub unsafe extern "C" fn ck_par(thunks: *const W, n: u64) -> W {
    let ts: Vec<W> = unsafe { std::slice::from_raw_parts(thunks, n as usize) }.to_vec();
    let spawned = pool().map_or(0, |p| p.take_par(ts.len().saturating_sub(1)));
    let mut out = Vec::with_capacity(ts.len());
    if spawned == 0 {
        for t in ts {
            out.push(apply(t, vec![UNIT]));
        }
        return crate::ops::ck_tuple_flat(new_tuple(&out));
    }
    let (first, rest) = ts.split_at(spawned);
    std::thread::scope(|sc| {
        let hs: Vec<_> = first
            .iter()
            .map(|t| {
                let t = Send2(*t);
                let trap = crate::prog::current_trap();
                let work = crate::prog::current_work();
                let prog = crate::prog::current();
                std::thread::Builder::new()
                    .stack_size(crate::sched::WORKER_STACK)
                    .spawn_scoped(sc, move || {
                        let t = t;
                        crate::overflow::thread_init();
                        crate::prog::set_trap(trap.clone());
                        crate::prog::set_work(work);
                        // In compile-time evaluation, within its program,
                        // on a fiber whose overflow comes back as a runtime
                        // error.
                        let Some(tx) = trap else { return Send2(apply(t.0, vec![UNIT])) };
                        let run = move || crate::fiber::recoverable(crate::fiber::STACK, move || apply(t.0, vec![UNIT]));
                        let r = match prog {
                            Some(p) => crate::prog::within(p, run),
                            None => run(),
                        };
                        match r {
                            Some(w) => Send2(w),
                            None => {
                                let _ = tx.send(Err(crate::prog::STACK_OVERFLOW.to_string()));
                                loop {
                                    std::thread::park();
                                }
                            }
                        }
                    })
                    .expect("spawn a `par` thread")
            })
            .collect();
        let mine: Vec<W> = rest.iter().map(|t| apply(*t, vec![UNIT])).collect();
        for h in hs {
            out.push(h.join().unwrap_or_else(|_| fatal("a `par` thread failed")).0);
        }
        out.extend(mine);
    });
    if let Some(p) = pool() {
        p.give_par(spawned);
    }
    crate::ops::ck_tuple_flat(new_tuple(&out))
}

/// Component `i` and the rest after it, owned (#673).
fn ck_tuple_rest_owned(t: W, i: usize) -> W {
    crate::ops::ck_tuple_rest(t, i as W)
}
