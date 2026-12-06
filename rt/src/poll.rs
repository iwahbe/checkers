//! Waiting for pipes without holding a thread (M16, #607, §13.8): our ends of
//! a child's pipes are non-blocking; a read or write that would block parks
//! the behaviour and registers the descriptor with one poller thread
//! (`epoll` on Linux, `kqueue` on macOS, #619), which wakes it when the
//! descriptor is ready. Off a fiber, the thread waits in `poll` instead.
//! Sleeping (`std.time.sleep`) is a timer in the same poller: a `timerfd`
//! on Linux, an `EVFILT_TIMER` event on macOS.
//!
//! Sockets (`std.net`) wait the same way, and a wait of theirs also ends at
//! a deadline or when another behaviour stops it (`wait_until`): the poller
//! keeps the deadlines in order and sleeps no later than the first, and a
//! `Stop` takes a socket's wait out of the poller and wakes its behaviour.

use crate::fiber::{self, Waker};
use std::collections::{BTreeSet, HashMap};
use std::io::{Read, Write};
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::sync::{Mutex, OnceLock};

/// The registered waits: each one's descriptor, what resumes it, and its
/// deadline; the deadlines in order.
#[derive(Default)]
struct Waits {
    /// The last token given out.
    last: u64,
    each: HashMap<u64, (RawFd, Waker, Option<u64>)>,
    deadlines: BTreeSet<(u64, u64)>,
}

impl Waits {
    fn add(&mut self, fd: RawFd, wake: Waker, deadline: Option<u64>) -> u64 {
        self.last += 1;
        let t = self.last;
        self.each.insert(t, (fd, wake, deadline));
        if let Some(d) = deadline {
            self.deadlines.insert((d, t));
        }
        t
    }

    fn take(&mut self, token: u64) -> Option<(RawFd, Waker)> {
        let (fd, wake, deadline) = self.each.remove(&token)?;
        if let Some(d) = deadline {
            self.deadlines.remove(&(d, token));
        }
        Some((fd, wake))
    }
}

struct Poller {
    /// The `epoll` or `kqueue` descriptor.
    epfd: RawFd,
    waits: Mutex<Waits>,
    /// Written to wake the poller when a wait with an earlier deadline than
    /// any it sleeps for is added; the read end is registered as `KICK`.
    kick: OwnedFd,
}

/// The token of the poller's own pipe.
const KICK: u64 = u64::MAX;

/// The system's poller: create one, add a one-shot wait, wait for events.
#[cfg(target_os = "linux")]
mod sys {
    use std::os::fd::RawFd;

    pub fn create() -> RawFd {
        unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) }
    }

    /// Wake `token` once `fd` is readable (or writable); false if it can't be polled.
    pub fn add(ep: RawFd, fd: RawFd, write: bool, token: u64) -> bool {
        let ev = if write { libc::EPOLLOUT } else { libc::EPOLLIN };
        let mut e = libc::epoll_event { events: (ev | libc::EPOLLONESHOT | libc::EPOLLRDHUP) as u32, u64: token };
        unsafe { libc::epoll_ctl(ep, libc::EPOLL_CTL_ADD, fd, &mut e) == 0 }
    }

    /// Wake `token` whenever `fd` is readable, for as long as it is open.
    pub fn add_always(ep: RawFd, fd: RawFd, token: u64) -> bool {
        let mut e = libc::epoll_event { events: libc::EPOLLIN as u32, u64: token };
        unsafe { libc::epoll_ctl(ep, libc::EPOLL_CTL_ADD, fd, &mut e) == 0 }
    }

    /// A one-shot wait that fired, removed so the descriptor can be added again.
    pub fn remove(ep: RawFd, fd: RawFd) {
        unsafe { libc::epoll_ctl(ep, libc::EPOLL_CTL_DEL, fd, std::ptr::null_mut()) };
    }

    /// A one-shot wait that may not have fired, removed.
    pub fn cancel(ep: RawFd, fd: RawFd, _write: bool) {
        remove(ep, fd)
    }

    /// Wait for events, for at most `ns` nanoseconds if given: their tokens,
    /// or `None` on an error other than an interruption.
    pub fn wait(ep: RawFd, ns: Option<u64>, out: &mut Vec<u64>) -> Option<()> {
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 64];
        // In whole milliseconds, rounded up: the deadline has passed on waking.
        let ms = ns.map_or(-1, |ns| ns.div_ceil(1_000_000).min(i32::MAX as u64) as i32);
        let n = unsafe { libc::epoll_wait(ep, events.as_mut_ptr(), events.len() as i32, ms) };
        if n < 0 {
            return (std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted).then_some(());
        }
        out.extend(events[..n as usize].iter().map(|e| e.u64));
        Some(())
    }
}

#[cfg(target_vendor = "apple")]
mod sys {
    use std::os::fd::RawFd;

    pub fn create() -> RawFd {
        let kq = unsafe { libc::kqueue() };
        if kq >= 0 {
            unsafe { libc::fcntl(kq, libc::F_SETFD, libc::FD_CLOEXEC) };
        }
        kq
    }

    fn change(fd: RawFd, write: bool, flags: u16, token: u64) -> libc::kevent {
        libc::kevent {
            ident: fd as libc::uintptr_t,
            filter: if write { libc::EVFILT_WRITE } else { libc::EVFILT_READ },
            flags,
            fflags: 0,
            data: 0,
            udata: token as *mut libc::c_void,
        }
    }

    /// Wake `token` once `fd` is readable (or writable); false if it can't be polled.
    pub fn add(kq: RawFd, fd: RawFd, write: bool, token: u64) -> bool {
        let ch = change(fd, write, libc::EV_ADD | libc::EV_ONESHOT, token);
        unsafe { libc::kevent(kq, &ch, 1, std::ptr::null_mut(), 0, std::ptr::null()) == 0 }
    }

    /// Wake `token` whenever `fd` is readable, for as long as it is open.
    pub fn add_always(kq: RawFd, fd: RawFd, token: u64) -> bool {
        let ch = change(fd, false, libc::EV_ADD, token);
        unsafe { libc::kevent(kq, &ch, 1, std::ptr::null_mut(), 0, std::ptr::null()) == 0 }
    }

    /// A one-shot `kqueue` event removes itself.
    pub fn remove(_kq: RawFd, _fd: RawFd) {}

    /// A one-shot wait that may not have fired, removed (if it fired, it is
    /// gone already, and deleting it fails harmlessly).
    pub fn cancel(kq: RawFd, fd: RawFd, write: bool) {
        let ch = change(fd, write, libc::EV_DELETE, 0);
        unsafe { libc::kevent(kq, &ch, 1, std::ptr::null_mut(), 0, std::ptr::null()) };
    }

    /// Wake `token` once `ns` nanoseconds have passed, counting while the
    /// machine sleeps (`NOTE_MACH_CONTINUOUS_TIME`, as `CLOCK_MONOTONIC_RAW`
    /// counts); false if the timer can't be added.
    pub fn add_timer(kq: RawFd, ns: u64, token: u64) -> bool {
        let ch = libc::kevent {
            ident: token as libc::uintptr_t,
            filter: libc::EVFILT_TIMER,
            flags: libc::EV_ADD | libc::EV_ONESHOT,
            fflags: libc::NOTE_NSECONDS | libc::NOTE_MACH_CONTINUOUS_TIME,
            data: ns.min(i64::MAX as u64) as libc::intptr_t,
            udata: token as *mut libc::c_void,
        };
        unsafe { libc::kevent(kq, &ch, 1, std::ptr::null_mut(), 0, std::ptr::null()) == 0 }
    }

    /// Wait for events, for at most `ns` nanoseconds if given: their tokens,
    /// or `None` on an error other than an interruption.
    pub fn wait(kq: RawFd, ns: Option<u64>, out: &mut Vec<u64>) -> Option<()> {
        let mut events: [libc::kevent; 64] = unsafe { std::mem::zeroed() };
        let spec = ns.map(|ns| libc::timespec {
            tv_sec: (ns / 1_000_000_000).min(i64::MAX as u64) as libc::time_t,
            tv_nsec: (ns % 1_000_000_000) as libc::c_long,
        });
        let limit = spec.as_ref().map_or(std::ptr::null(), |t| t as *const libc::timespec);
        let n = unsafe { libc::kevent(kq, std::ptr::null(), 0, events.as_mut_ptr(), events.len() as i32, limit) };
        if n < 0 {
            return (std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted).then_some(());
        }
        out.extend(events[..n as usize].iter().map(|e| e.udata as u64));
        Some(())
    }
}

static POLLER: OnceLock<Poller> = OnceLock::new();

fn poller() -> &'static Poller {
    POLLER.get_or_init(|| {
        let epfd = sys::create();
        if epfd < 0 {
            crate::prog::fatal("could not create the I/O poller");
        }
        let (read, kick) = pipe().unwrap_or_else(|| crate::prog::fatal("could not create the I/O poller"));
        if !sys::add_always(epfd, read.as_raw_fd(), KICK) {
            crate::prog::fatal("could not create the I/O poller");
        }
        std::thread::Builder::new()
            .name("checkers-poller".into())
            .stack_size(1 << 20)
            .spawn(move || serve(read))
            .unwrap_or_else(|_| crate::prog::fatal("could not start the I/O poller"));
        Poller { epfd, waits: Mutex::new(Waits::default()), kick }
    })
}

/// A non-blocking pipe, closed on `exec`: its read end and write end.
fn pipe() -> Option<(OwnedFd, OwnedFd)> {
    use std::os::fd::FromRawFd;
    let mut fds = [0; 2];
    if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
        return None;
    }
    for fd in fds {
        unsafe {
            libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
            libc::fcntl(fd, libc::F_SETFL, libc::fcntl(fd, libc::F_GETFL) | libc::O_NONBLOCK);
        }
    }
    Some(unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) })
}

fn serve(kicked: OwnedFd) {
    let p = poller();
    let mut tokens = Vec::new();
    loop {
        tokens.clear();
        let first = p.waits.lock().unwrap_or_else(|e| e.into_inner()).deadlines.first().map(|d| d.0);
        if sys::wait(p.epfd, first.map(|d| d.saturating_sub(now())), &mut tokens).is_none() {
            crate::prog::fatal("the I/O poller failed");
        }
        for token in &tokens {
            if *token == KICK {
                let mut buf = [0u8; 64];
                while unsafe { libc::read(kicked.as_raw_fd(), buf.as_mut_ptr() as *mut libc::c_void, buf.len()) } > 0 {}
                continue;
            }
            let w = p.waits.lock().unwrap_or_else(|e| e.into_inner()).take(*token);
            if let Some((fd, wake)) = w {
                sys::remove(p.epfd, fd);
                wake();
            }
        }
        // Waits whose deadline has passed end now.
        let t = now();
        loop {
            let next = p.waits.lock().unwrap_or_else(|e| e.into_inner()).deadlines.first().copied();
            match next {
                Some((d, token)) if d <= t => cancel(token),
                _ => break,
            }
        }
    }
}

/// End a registered wait: its descriptor out of the poller, its behaviour
/// resumed. Nothing happens if the wait has ended already.
fn cancel(token: u64) {
    let p = poller();
    let w = p.waits.lock().unwrap_or_else(|e| e.into_inner()).take(token);
    if let Some((fd, wake)) = w {
        sys::cancel(p.epfd, fd, false);
        sys::cancel(p.epfd, fd, true);
        wake();
    }
}

/// Wait until `fd` can be read (or written): parked on a fiber, else in `poll`.
fn wait(fd: RawFd, write: bool) {
    if !fiber::on_fiber() {
        let mut pfd = libc::pollfd { fd, events: if write { libc::POLLOUT } else { libc::POLLIN }, revents: 0 };
        unsafe { libc::poll(&mut pfd, 1, -1) };
        return;
    }
    fiber::park(Box::new(move |wake: Waker| {
        let p = poller();
        let token = p.waits.lock().unwrap_or_else(|e| e.into_inner()).add(fd, wake, None);
        if !sys::add(p.epfd, fd, write, token) {
            // Can't be polled after all: let the caller retry, which blocks or fails.
            let w = p.waits.lock().unwrap_or_else(|e| e.into_inner()).take(token);
            if let Some((_, wake)) = w {
                wake();
            }
        }
    }));
}

/// The monotonic clock in nanoseconds: `CLOCK_BOOTTIME` on Linux and
/// `CLOCK_MONOTONIC_RAW` (`mach_continuous_time`) on macOS, both of which
/// count while the machine is suspended.
pub fn now() -> u64 {
    #[cfg(target_os = "linux")]
    const CLOCK: libc::clockid_t = libc::CLOCK_BOOTTIME;
    #[cfg(target_vendor = "apple")]
    const CLOCK: libc::clockid_t = libc::CLOCK_MONOTONIC_RAW;
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    if unsafe { libc::clock_gettime(CLOCK, &mut t) } != 0 {
        crate::prog::fatal("could not read the clock");
    }
    (t.tv_sec as u64).saturating_mul(1_000_000_000).saturating_add(t.tv_nsec as u64)
}

/// Wait for `ns` nanoseconds at least, by `now`'s clock: on a fiber the
/// behaviour parks and a timer in the poller wakes it.
pub fn sleep(ns: u64) {
    let end = now().saturating_add(ns);
    loop {
        let t = now();
        if t >= end {
            return;
        }
        sleep_once(end - t);
    }
}

/// Wait for about `ns` nanoseconds (more than zero): `sleep` checks the clock after.
#[cfg(target_os = "linux")]
fn sleep_once(ns: u64) {
    let fd = unsafe { libc::timerfd_create(libc::CLOCK_BOOTTIME, libc::TFD_NONBLOCK | libc::TFD_CLOEXEC) };
    if fd < 0 {
        crate::prog::fatal("could not create a timer");
    }
    let fd = unsafe { <OwnedFd as std::os::fd::FromRawFd>::from_raw_fd(fd) };
    let secs = (ns / 1_000_000_000).min(i64::MAX as u64);
    let spec = libc::itimerspec {
        it_interval: libc::timespec { tv_sec: 0, tv_nsec: 0 },
        it_value: libc::timespec { tv_sec: secs as libc::time_t, tv_nsec: (ns % 1_000_000_000) as libc::c_long },
    };
    if unsafe { libc::timerfd_settime(fd.as_raw_fd(), 0, &spec, std::ptr::null_mut()) } != 0 {
        crate::prog::fatal("could not set a timer");
    }
    let mut expirations = [0u8; 8];
    loop {
        let n = unsafe { libc::read(fd.as_raw_fd(), expirations.as_mut_ptr() as *mut libc::c_void, 8) };
        if n == 8 {
            return;
        }
        let e = std::io::Error::last_os_error();
        if would_block(&e) {
            wait(fd.as_raw_fd(), false);
        } else if e.kind() != std::io::ErrorKind::Interrupted {
            crate::prog::fatal("could not wait for a timer");
        }
    }
}

#[cfg(target_vendor = "apple")]
fn sleep_once(ns: u64) {
    if !fiber::on_fiber() {
        std::thread::sleep(std::time::Duration::from_nanos(ns));
        return;
    }
    fiber::park(Box::new(move |wake: Waker| {
        let p = poller();
        let token = p.waits.lock().unwrap_or_else(|e| e.into_inner()).add(-1, wake, None);
        if !sys::add_timer(p.epfd, ns, token) {
            // `sleep` finds the time not yet passed and tries again.
            let w = p.waits.lock().unwrap_or_else(|e| e.into_inner()).take(token);
            if let Some((_, wake)) = w {
                wake();
            }
        }
    }));
}

/// One end of a pipe, non-blocking.
pub struct PollFd(OwnedFd);

impl PollFd {
    pub fn new(fd: OwnedFd) -> PollFd {
        unsafe {
            let raw = fd.as_raw_fd();
            let flags = libc::fcntl(raw, libc::F_GETFL);
            libc::fcntl(raw, libc::F_SETFL, flags | libc::O_NONBLOCK);
        }
        PollFd(fd)
    }
}

impl crate::obj::IntoFd for PollFd {
    fn into_fd(self) -> OwnedFd {
        self.0
    }
}

fn would_block(e: &std::io::Error) -> bool {
    e.kind() == std::io::ErrorKind::WouldBlock
}

impl Read for PollFd {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        loop {
            let n = unsafe { libc::read(self.0.as_raw_fd(), buf.as_mut_ptr() as *mut libc::c_void, buf.len()) };
            if n >= 0 {
                return Ok(n as usize);
            }
            let e = std::io::Error::last_os_error();
            if would_block(&e) {
                wait(self.0.as_raw_fd(), false);
            } else if e.kind() != std::io::ErrorKind::Interrupted {
                return Err(e);
            }
        }
    }
}

impl Write for PollFd {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        loop {
            let n = unsafe { libc::write(self.0.as_raw_fd(), buf.as_ptr() as *const libc::c_void, buf.len()) };
            if n >= 0 {
                return Ok(n as usize);
            }
            let e = std::io::Error::last_os_error();
            if would_block(&e) {
                wait(self.0.as_raw_fd(), true);
            } else if e.kind() != std::io::ErrorKind::Interrupted {
                return Err(e);
            }
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// What can end a socket's waits from another behaviour (`std.net`'s
/// `Stopper`): once stopped, the wait in progress ends, and so does every
/// later one.
#[derive(Default)]
pub struct Stop {
    state: Mutex<StopState>,
}

#[derive(Default)]
struct StopState {
    stopped: bool,
    /// The wait in progress, if one is registered.
    waiting: Option<u64>,
}

impl Stop {
    pub fn stopped(&self) -> bool {
        self.state.lock().unwrap_or_else(|e| e.into_inner()).stopped
    }

    /// Stop: the wait in progress ends now.
    pub fn stop(&self) {
        let mut st = self.state.lock().unwrap_or_else(|e| e.into_inner());
        st.stopped = true;
        if let Some(token) = st.waiting.take() {
            cancel(token);
        }
    }
}

/// How a wait of `wait_until` ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Woke {
    /// The descriptor may be ready (or the wait ended early): try again.
    Ready,
    TimedOut,
    Stopped,
}

/// Wait until `fd` can be read (or written), until the clock reaches
/// `deadline` (`now`'s nanoseconds), or until `stop` is stopped, whichever
/// comes first. On a fiber the behaviour parks; elsewhere the thread
/// waits, for the same poller to wake it.
pub fn wait_until(fd: RawFd, write: bool, deadline: Option<u64>, stop: &std::sync::Arc<Stop>) -> Woke {
    let ended = |stop: &Stop| {
        if stop.stopped() {
            Some(Woke::Stopped)
        } else if deadline.is_some_and(|d| now() >= d) {
            Some(Woke::TimedOut)
        } else {
            None
        }
    };
    if let Some(w) = ended(stop) {
        return w;
    }
    let token = std::sync::Arc::new(Mutex::new(None::<u64>));
    let register = {
        let stop = stop.clone();
        let token = token.clone();
        move |wake: Waker| {
            let p = poller();
            let mut st = stop.state.lock().unwrap_or_else(|e| e.into_inner());
            if st.stopped {
                drop(st);
                wake();
                return;
            }
            let t = p.waits.lock().unwrap_or_else(|e| e.into_inner()).add(fd, wake, deadline);
            st.waiting = Some(t);
            *token.lock().unwrap_or_else(|e| e.into_inner()) = Some(t);
            drop(st);
            if !sys::add(p.epfd, fd, write, t) {
                // Can't be polled: the caller's next try fails.
                cancel(t);
                return;
            }
            // The poller may sleep past this deadline: wake it to look again.
            let first = p.waits.lock().unwrap_or_else(|e| e.into_inner()).deadlines.first().map(|d| d.1);
            if deadline.is_some() && first == Some(t) {
                unsafe { libc::write(p.kick.as_raw_fd(), [0u8].as_ptr() as *const libc::c_void, 1) };
            }
        }
    };
    if fiber::on_fiber() {
        fiber::park(Box::new(register));
    } else {
        let done = std::sync::Arc::new((Mutex::new(false), std::sync::Condvar::new()));
        let signal = done.clone();
        register(Box::new(move || {
            *signal.0.lock().unwrap_or_else(|e| e.into_inner()) = true;
            signal.1.notify_one();
        }));
        let mut d = done.0.lock().unwrap_or_else(|e| e.into_inner());
        while !*d {
            d = done.1.wait(d).unwrap_or_else(|e| e.into_inner());
        }
    }
    // The wait is over: a later `stop` has nothing to cancel.
    let t = *token.lock().unwrap_or_else(|e| e.into_inner());
    let mut st = stop.state.lock().unwrap_or_else(|e| e.into_inner());
    if st.waiting.is_some() && st.waiting == t {
        st.waiting = None;
    }
    drop(st);
    ended(stop).unwrap_or(Woke::Ready)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    /// A wait off a fiber ends at its deadline, not before.
    #[test]
    fn a_wait_ends_at_its_deadline() {
        let (read, _write) = pipe().unwrap();
        let start = now();
        let w = wait_until(read.as_raw_fd(), false, Some(start + 30_000_000), &Arc::new(Stop::default()));
        assert_eq!(w, Woke::TimedOut);
        assert!(now() >= start + 30_000_000);
    }

    /// A stop from another thread ends a wait with no deadline, and every
    /// later one at once.
    #[test]
    fn a_stop_ends_a_wait() {
        let (read, _write) = pipe().unwrap();
        let stop = Arc::new(Stop::default());
        let s = stop.clone();
        let stopper = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(30));
            s.stop();
        });
        assert_eq!(wait_until(read.as_raw_fd(), false, None, &stop), Woke::Stopped);
        stopper.join().unwrap();
        assert_eq!(wait_until(read.as_raw_fd(), false, None, &stop), Woke::Stopped);
    }

    /// A descriptor that becomes ready ends the wait before its deadline.
    #[test]
    fn a_ready_descriptor_ends_a_wait() {
        let (read, write) = pipe().unwrap();
        let writer = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(30));
            unsafe { libc::write(write.as_raw_fd(), [1u8].as_ptr() as *const libc::c_void, 1) };
            write
        });
        let deadline = now() + 10_000_000_000;
        assert_eq!(wait_until(read.as_raw_fd(), false, Some(deadline), &Arc::new(Stop::default())), Woke::Ready);
        assert!(now() < deadline);
        drop(writer.join().unwrap());
    }
}
