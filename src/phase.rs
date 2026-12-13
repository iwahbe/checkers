//! `CHECKERS_PHASE_TIME=1`: where a compilation's time goes, phase by
//! phase. A phase's time is its own: while a phase runs inside another
//! (code generation erases, inlines and folds each function as it is
//! reached), the outer one's clock stops, so the times add up to the whole.

use std::cell::RefCell;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Whether `CHECKERS_PHASE_TIME` is set.
pub fn on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("CHECKERS_PHASE_TIME").is_some())
}

thread_local! {
    /// The phases running on this thread, innermost last, each with when
    /// its clock last started.
    static RUNNING: RefCell<Vec<(&'static str, Instant)>> = const { RefCell::new(Vec::new()) };
}

/// Each phase's time so far, in the order phases first ran.
static TOTALS: Mutex<Vec<(&'static str, Duration)>> = Mutex::new(Vec::new());

fn add(name: &'static str, d: Duration) {
    let mut t = TOTALS.lock().unwrap_or_else(|e| e.into_inner());
    match t.iter_mut().find(|(n, _)| *n == name) {
        Some((_, x)) => *x += d,
        None => t.push((name, d)),
    }
}

/// Run `f` as phase `name`.
pub fn time<T>(name: &'static str, f: impl FnOnce() -> T) -> T {
    if !on() {
        return f();
    }
    let now = Instant::now();
    RUNNING.with(|r| {
        let mut r = r.borrow_mut();
        if let Some((outer, since)) = r.last() {
            add(outer, now - *since);
        }
        r.push((name, now));
    });
    let out = f();
    let now = Instant::now();
    RUNNING.with(|r| {
        let mut r = r.borrow_mut();
        if let Some((n, since)) = r.pop() {
            add(n, now - since);
        }
        if let Some((_, since)) = r.last_mut() {
            *since = now;
        }
    });
    out
}

/// Print each phase's time (`file: phase N ms`) and start over.
pub fn report(file: &str) {
    if !on() {
        return;
    }
    let t = std::mem::take(&mut *TOTALS.lock().unwrap_or_else(|e| e.into_inner()));
    for (name, d) in t {
        eprintln!("{file}: {name} {:.1} ms", d.as_secs_f64() * 1000.0);
    }
}
