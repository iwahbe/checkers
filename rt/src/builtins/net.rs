//! Builtins of TCP sockets (`std.net`). Every socket is non-blocking: an
//! operation that would block waits in the poller (`crate::poll::wait_until`),
//! which parks its behaviour, until the socket is ready, its deadline
//! passes or a `Stopper` stops it. Resolving a name can't be polled: it runs
//! on the blocking pool (§13.8).
//!
//! Addresses and errors cross to Checkers as plain data, which `std.net`
//! turns into its types: an address as `(bytes, zone, port)` (`NetAddr`), an
//! error as `(kind, code, reason)` (`Fail`).

#[allow(unused_imports)]
use super::*;
use crate::obj::{NetAddr, Sock};
use crate::poll::{wait_until, Stop, Woke};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::sync::Arc;

/// Each builtin: its standard-library name, symbol and function.
pub const TABLE: &[Builtin] = &[
    ("std.net.os_listen", "ckb_net_os_listen", ckb_net_os_listen),
    ("std.net.os_accept", "ckb_net_os_accept", ckb_net_os_accept),
    ("std.net.os_local", "ckb_net_os_local", ckb_net_os_local),
    ("std.net.os_close_listener", "ckb_net_os_close_listener", ckb_net_os_close_listener),
    ("std.net.os_connect", "ckb_net_os_connect", ckb_net_os_connect),
    ("std.net.os_read", "ckb_net_os_read", ckb_net_os_read),
    ("std.net.os_write", "ckb_net_os_write", ckb_net_os_write),
    ("std.net.os_shutdown_write", "ckb_net_os_shutdown_write", ckb_net_os_shutdown_write),
    ("std.net.os_close", "ckb_net_os_close", ckb_net_os_close),
    ("std.net.os_peer", "ckb_net_os_peer", ckb_net_os_peer),
    ("std.net.os_local_of", "ckb_net_os_local_of", ckb_net_os_local_of),
    ("std.net.os_deadlines", "ckb_net_os_deadlines", ckb_net_os_deadlines),
    ("std.net.os_configure", "ckb_net_os_configure", ckb_net_os_configure),
    ("std.net.os_resolve", "ckb_net_os_resolve", ckb_net_os_resolve),
    ("std.net.os_message", "ckb_net_os_message", ckb_net_os_message),
    ("std.net.stopper", "ckb_net_stopper", ckb_net_stopper),
    ("std.net.conn_stopper", "ckb_net_conn_stopper", ckb_net_conn_stopper),
    ("std.net.stop", "ckb_net_stop", ckb_net_stop),
];

// ── errors ──────────────────────────────────────────────────────────────────

/// The kinds of `std.net.NetError`, in its order: `kind` of `Fail`.
#[derive(Clone, Copy)]
enum Kind {
    TimedOut = 0,
    Stopped = 1,
    Denied = 2,
    Refused = 3,
    Reset = 4,
    Aborted = 5,
    Unreachable = 6,
    AddrInUse = 7,
    AddrUnavailable = 8,
    Exhausted = 9,
    NoSuchHost = 10,
    ResolveFailed = 11,
    Other = 12,
}

/// Why an operation failed, as `std.net` reads it: a kind, the system's
/// error number (for `Other`), and the resolver's reason (`ResolveFailed`).
struct Fail(Kind, i32, String);

impl Fail {
    fn of(k: Kind) -> Fail {
        Fail(k, 0, String::new())
    }

    /// The kind of a system error number.
    fn os(code: i32) -> Fail {
        let k = match code {
            libc::ETIMEDOUT => Kind::TimedOut,
            libc::EACCES | libc::EPERM => Kind::Denied,
            libc::ECONNREFUSED => Kind::Refused,
            libc::ECONNRESET | libc::EPIPE => Kind::Reset,
            libc::ECONNABORTED => Kind::Aborted,
            libc::ENETUNREACH | libc::EHOSTUNREACH | libc::ENETDOWN | libc::EHOSTDOWN => Kind::Unreachable,
            libc::EADDRINUSE => Kind::AddrInUse,
            libc::EADDRNOTAVAIL => Kind::AddrUnavailable,
            libc::EMFILE | libc::ENFILE | libc::ENOBUFS | libc::ENOMEM => Kind::Exhausted,
            _ => Kind::Other,
        };
        Fail(k, code, String::new())
    }

    fn last() -> Fail {
        Fail::os(errno())
    }

    fn woke(w: Woke) -> Fail {
        Fail::of(if w == Woke::Stopped { Kind::Stopped } else { Kind::TimedOut })
    }

    /// As `(kind, code, reason)`.
    fn word(self) -> W {
        new_tuple(&[nat(self.0 as usize), nat(self.1.max(0) as usize), new_str(&self.2)])
    }
}

fn errno() -> i32 {
    std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
}

fn result(r: Result<W, Fail>) -> W {
    match r {
        Ok(v) => ok(v),
        Err(f) => err(f.word()),
    }
}

// ── addresses ───────────────────────────────────────────────────────────────

/// A `(bytes, zone, port)` from Checkers (borrowed).
fn addr_of(w: W) -> NetAddr {
    let zone = u32::try_from(count(field(w, 1))).unwrap_or_else(|_| bug("a zone out of range"));
    let port = u16::try_from(count(field(w, 2))).unwrap_or_else(|_| bug("a port out of range"));
    (b(field(w, 0)).to_vec(), zone, port)
}

fn addr_word(a: &NetAddr) -> W {
    new_tuple(&[new_bytes(&a.0), nat(a.1 as usize), nat(a.2 as usize)])
}

/// An address as the system takes it, and its length.
fn sockaddr(a: &NetAddr) -> (libc::sockaddr_storage, libc::socklen_t) {
    let mut ss: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
    if a.0.len() == 4 {
        let sin = unsafe { &mut *(&mut ss as *mut _ as *mut libc::sockaddr_in) };
        sin.sin_family = libc::AF_INET as libc::sa_family_t;
        sin.sin_port = a.2.to_be();
        sin.sin_addr.s_addr = u32::from_ne_bytes([a.0[0], a.0[1], a.0[2], a.0[3]]);
        #[cfg(target_vendor = "apple")]
        {
            sin.sin_len = std::mem::size_of::<libc::sockaddr_in>() as u8;
        }
        (ss, std::mem::size_of::<libc::sockaddr_in>() as libc::socklen_t)
    } else {
        let sin6 = unsafe { &mut *(&mut ss as *mut _ as *mut libc::sockaddr_in6) };
        sin6.sin6_family = libc::AF_INET6 as libc::sa_family_t;
        sin6.sin6_port = a.2.to_be();
        sin6.sin6_addr.s6_addr.copy_from_slice(&a.0[..16]);
        sin6.sin6_scope_id = a.1;
        #[cfg(target_vendor = "apple")]
        {
            sin6.sin6_len = std::mem::size_of::<libc::sockaddr_in6>() as u8;
        }
        (ss, std::mem::size_of::<libc::sockaddr_in6>() as libc::socklen_t)
    }
}

/// The address the system gave, if it is IPv4 or IPv6.
fn from_sockaddr(ss: &libc::sockaddr_storage) -> Option<NetAddr> {
    match ss.ss_family as i32 {
        libc::AF_INET => {
            let sin = unsafe { &*(ss as *const _ as *const libc::sockaddr_in) };
            Some((sin.sin_addr.s_addr.to_ne_bytes().to_vec(), 0, u16::from_be(sin.sin_port)))
        }
        libc::AF_INET6 => {
            let sin6 = unsafe { &*(ss as *const _ as *const libc::sockaddr_in6) };
            Some((sin6.sin6_addr.s6_addr.to_vec(), sin6.sin6_scope_id, u16::from_be(sin6.sin6_port)))
        }
        _ => None,
    }
}

/// The socket's own address (`getsockname`), or its peer's.
fn name_of(fd: RawFd, peer: bool) -> Result<NetAddr, Fail> {
    let mut ss: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
    let mut n = std::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t;
    let p = &mut ss as *mut _ as *mut libc::sockaddr;
    let r = unsafe { if peer { libc::getpeername(fd, p, &mut n) } else { libc::getsockname(fd, p, &mut n) } };
    if r != 0 {
        return Err(Fail::last());
    }
    from_sockaddr(&ss).ok_or_else(|| Fail::os(libc::EAFNOSUPPORT))
}

// ── sockets ─────────────────────────────────────────────────────────────────

/// A new TCP socket of the address's family: non-blocking, closed on `exec`,
/// and (on macOS) without `SIGPIPE`.
fn socket(a: &NetAddr) -> Result<OwnedFd, Fail> {
    let family = if a.0.len() == 4 { libc::AF_INET } else { libc::AF_INET6 };
    #[cfg(target_os = "linux")]
    let fd = unsafe { libc::socket(family, libc::SOCK_STREAM | libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC, 0) };
    #[cfg(target_vendor = "apple")]
    let fd = unsafe { libc::socket(family, libc::SOCK_STREAM, 0) };
    if fd < 0 {
        return Err(Fail::last());
    }
    let fd = unsafe { OwnedFd::from_raw_fd(fd) };
    #[cfg(target_vendor = "apple")]
    {
        set_nonblocking(fd.as_raw_fd());
        set_option(fd.as_raw_fd(), libc::SOL_SOCKET, libc::SO_NOSIGPIPE, 1)?;
    }
    Ok(fd)
}

#[cfg(target_vendor = "apple")]
fn set_nonblocking(fd: RawFd) {
    unsafe {
        libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
        libc::fcntl(fd, libc::F_SETFL, libc::fcntl(fd, libc::F_GETFL) | libc::O_NONBLOCK);
    }
}

/// Set an integer socket option.
fn set_option(fd: RawFd, level: i32, name: i32, v: i32) -> Result<(), Fail> {
    let r = unsafe { libc::setsockopt(fd, level, name, &v as *const i32 as *const libc::c_void, std::mem::size_of::<i32>() as libc::socklen_t) };
    if r == 0 { Ok(()) } else { Err(Fail::last()) }
}

/// A connection's options (`net.ConnOpts`): no delay, keepalive after so
/// many nanoseconds, the send and receive buffers' sizes.
struct Opts {
    nodelay: bool,
    keepalive: Option<u64>,
    send: Option<usize>,
    recv: Option<usize>,
}

/// `net.conn_defaults`, which every new connection starts with.
const DEFAULTS: Opts = Opts { nodelay: true, keepalive: Some(15_000_000_000), send: None, recv: None };

fn configure(fd: RawFd, o: &Opts) -> Result<(), Fail> {
    let int = |n: u64| i32::try_from(n).unwrap_or(i32::MAX);
    set_option(fd, libc::IPPROTO_TCP, libc::TCP_NODELAY, o.nodelay as i32)?;
    match o.keepalive {
        None => set_option(fd, libc::SOL_SOCKET, libc::SO_KEEPALIVE, 0)?,
        Some(ns) => {
            // Whole seconds, at least one: what the system counts in.
            let secs = int(ns.div_ceil(1_000_000_000).max(1));
            set_option(fd, libc::SOL_SOCKET, libc::SO_KEEPALIVE, 1)?;
            #[cfg(target_os = "linux")]
            set_option(fd, libc::IPPROTO_TCP, libc::TCP_KEEPIDLE, secs)?;
            #[cfg(target_vendor = "apple")]
            set_option(fd, libc::IPPROTO_TCP, libc::TCP_KEEPALIVE, secs)?;
            set_option(fd, libc::IPPROTO_TCP, libc::TCP_KEEPINTVL, secs)?;
        }
    }
    if let Some(n) = o.send {
        set_option(fd, libc::SOL_SOCKET, libc::SO_SNDBUF, int(n as u64))?;
    }
    if let Some(n) = o.recv {
        set_option(fd, libc::SOL_SOCKET, libc::SO_RCVBUF, int(n as u64))?;
    }
    Ok(())
}

fn new_sock(fd: OwnedFd, local: NetAddr, peer: NetAddr) -> Arc<Sock> {
    Arc::new(Sock {
        fd: std::sync::Mutex::new(Some(fd)),
        stop: Arc::new(Stop::default()),
        deadlines: std::sync::Mutex::new((None, None)),
        local,
        peer,
    })
}

/// A new connection on `fd`, configured with the defaults.
fn new_conn(fd: OwnedFd, peer: NetAddr) -> Result<W, Fail> {
    configure(fd.as_raw_fd(), &DEFAULTS)?;
    let local = name_of(fd.as_raw_fd(), false)?;
    Ok(new_obj(Obj::Conn(new_sock(fd, local, peer))))
}

fn listener<'a>(w: W) -> &'a Arc<Sock> {
    match obj(w) {
        Some(Obj::Listener(s)) => s,
        _ => bug("expected a listener"),
    }
}

fn conn<'a>(w: W) -> &'a Arc<Sock> {
    match obj(w) {
        Some(Obj::Conn(s)) => s,
        _ => bug("expected a connection"),
    }
}

/// The socket's descriptor, which is open as long as Checkers holds it.
fn fd_of(s: &Sock) -> RawFd {
    s.fd.lock().unwrap_or_else(|e| e.into_inner()).as_ref().map(|f| f.as_raw_fd()).unwrap_or_else(|| bug("a closed socket"))
}

fn close_sock(s: &Sock) -> W {
    let fd = s.fd.lock().unwrap_or_else(|e| e.into_inner()).take();
    let fd = fd.unwrap_or_else(|| bug("a closed socket"));
    result(crate::obj::close_fd(fd).map(|()| UNIT).map_err(|e| Fail::os(e.raw_os_error().unwrap_or(0))))
}

/// Do `op` on the socket until it doesn't need to wait: on `EAGAIN` wait for
/// it to be ready (to write if `write`), up to `deadline`. Once the deadline
/// has passed, or the socket's `Stopper` has stopped it, `op` isn't tried
/// again, as in Go: a deadline bounds the whole phase, however the bytes
/// arrive.
fn retrying<T>(s: &Sock, write: bool, deadline: Option<u64>, mut op: impl FnMut(RawFd) -> isize, done: impl FnOnce(isize) -> T) -> Result<T, Fail> {
    let fd = fd_of(s);
    loop {
        if s.stop.stopped() {
            return Err(Fail::of(Kind::Stopped));
        }
        if deadline.is_some_and(|d| crate::poll::now() >= d) {
            return Err(Fail::of(Kind::TimedOut));
        }
        let n = op(fd);
        if n >= 0 {
            return Ok(done(n));
        }
        match errno() {
            libc::EINTR => {}
            e if e == libc::EAGAIN || e == libc::EWOULDBLOCK => match wait_until(fd, write, deadline, &s.stop) {
                Woke::Ready => {}
                w => return Err(Fail::woke(w)),
            },
            e => return Err(Fail::os(e)),
        }
    }
}

// ── listeners ───────────────────────────────────────────────────────────────

fn listen(a: &NetAddr, backlog: usize, reuse_port: bool, v6_only: bool) -> Result<W, Fail> {
    let fd = socket(a)?;
    let raw = fd.as_raw_fd();
    // A port whose earlier connections are still closing can be used at once.
    set_option(raw, libc::SOL_SOCKET, libc::SO_REUSEADDR, 1)?;
    if reuse_port {
        set_option(raw, libc::SOL_SOCKET, libc::SO_REUSEPORT, 1)?;
    }
    if a.0.len() == 16 {
        set_option(raw, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY, v6_only as i32)?;
    }
    let (ss, n) = sockaddr(a);
    if unsafe { libc::bind(raw, &ss as *const _ as *const libc::sockaddr, n) } != 0 {
        return Err(Fail::last());
    }
    if unsafe { libc::listen(raw, i32::try_from(backlog).unwrap_or(i32::MAX)) } != 0 {
        return Err(Fail::last());
    }
    let local = name_of(raw, false)?;
    Ok(new_obj(Obj::Listener(new_sock(fd, local.clone(), local))))
}

builtin!(ckb_net_os_listen, |a| result(listen(&addr_of(a[0]), count(a[1]), is_true(a[2]), is_true(a[3]))));

fn accept(s: &Sock) -> Result<W, Fail> {
    let mut ss: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
    let got = retrying(
        s,
        false,
        None,
        |fd| {
            let mut n = std::mem::size_of::<libc::sockaddr_storage>() as libc::socklen_t;
            let p = &mut ss as *mut _ as *mut libc::sockaddr;
            #[cfg(target_os = "linux")]
            let r = unsafe { libc::accept4(fd, p, &mut n, libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC) };
            #[cfg(target_vendor = "apple")]
            let r = unsafe { libc::accept(fd, p, &mut n) };
            r as isize
        },
        |fd| unsafe { OwnedFd::from_raw_fd(fd as RawFd) },
    )?;
    #[cfg(target_vendor = "apple")]
    {
        set_nonblocking(got.as_raw_fd());
        set_option(got.as_raw_fd(), libc::SOL_SOCKET, libc::SO_NOSIGPIPE, 1)?;
    }
    let peer = from_sockaddr(&ss).ok_or_else(|| Fail::os(libc::EAFNOSUPPORT))?;
    let c = new_conn(got, peer.clone())?;
    Ok(new_tuple(&[c, addr_word(&peer)]))
}

builtin!(ckb_net_os_accept, |a| new_tuple(&[result(accept(listener(a[0]))), dup(a[0])]));

builtin!(ckb_net_os_local, |a| new_tuple(&[addr_word(&listener(a[0]).local), dup(a[0])]));

builtin!(ckb_net_os_close_listener, |a| close_sock(listener(a[0])));

builtin!(ckb_net_stopper, |a| new_tuple(&[dup(a[0]), new_obj(Obj::Stopper(listener(a[0]).stop.clone()))]));

builtin!(ckb_net_conn_stopper, |a| new_tuple(&[dup(a[0]), new_obj(Obj::Stopper(conn(a[0]).stop.clone()))]));

builtin!(ckb_net_stop, |a| {
    match obj(a[0]) {
        Some(Obj::Stopper(s)) => s.stop(),
        _ => bug("expected a stopper"),
    }
    UNIT
});

// ── connections ─────────────────────────────────────────────────────────────

/// A deadline: `Option Nat`, nanoseconds of `poll::now`'s clock.
fn deadline(w: W) -> Option<u64> {
    if con_of(w) == prog().known.some { Some(u64::try_from(count(field(w, 0))).unwrap_or(u64::MAX)) } else { None }
}

fn connect(a: &NetAddr, until: Option<u64>) -> Result<W, Fail> {
    if until.is_some_and(|d| crate::poll::now() >= d) {
        return Err(Fail::of(Kind::TimedOut));
    }
    let fd = socket(a)?;
    let raw = fd.as_raw_fd();
    let (ss, n) = sockaddr(a);
    if unsafe { libc::connect(raw, &ss as *const _ as *const libc::sockaddr, n) } != 0 {
        let e = errno();
        if e != libc::EINPROGRESS && e != libc::EINTR {
            return Err(Fail::os(e));
        }
        // Nothing can stop it: there is no socket yet to hold a `Stopper`.
        let never = Arc::new(Stop::default());
        loop {
            match wait_until(raw, true, until, &never) {
                Woke::Ready => {}
                w => return Err(Fail::woke(w)),
            }
            let mut e: i32 = 0;
            let mut len = std::mem::size_of::<i32>() as libc::socklen_t;
            if unsafe { libc::getsockopt(raw, libc::SOL_SOCKET, libc::SO_ERROR, &mut e as *mut i32 as *mut libc::c_void, &mut len) } != 0 {
                return Err(Fail::last());
            }
            if e != 0 {
                return Err(Fail::os(e));
            }
            // Writable means connected, unless the wait ended early.
            match name_of(raw, true) {
                Ok(_) => break,
                Err(Fail(_, libc::ENOTCONN, _)) => continue,
                Err(f) => return Err(f),
            }
        }
    }
    new_conn(fd, a.clone())
}

builtin!(ckb_net_os_connect, |a| result(connect(&addr_of(a[0]), deadline(a[1]))));

/// The most one read takes: a read of more gives what has arrived, up to this.
const READ_MOST: usize = 1 << 18;

builtin!(ckb_net_os_read, |a| {
    let s = conn(a[1]);
    let mut buf = vec![0u8; count(a[0]).clamp(1, READ_MOST)];
    let until = s.deadlines.lock().unwrap_or_else(|e| e.into_inner()).0;
    let r = retrying(
        s,
        false,
        until,
        |fd| unsafe { libc::recv(fd, buf.as_mut_ptr() as *mut libc::c_void, buf.len(), 0) },
        |n| n as usize,
    );
    new_tuple(&[result(r.map(|n| new_bytes(&buf[..n]))), dup(a[1])])
});

/// What `send` is told: no `SIGPIPE` on Linux (macOS sets it on the socket).
#[cfg(target_os = "linux")]
const SEND_FLAGS: i32 = libc::MSG_NOSIGNAL;
#[cfg(target_vendor = "apple")]
const SEND_FLAGS: i32 = 0;

builtin!(ckb_net_os_write, |a| {
    let s = conn(a[1]);
    let bytes = b(a[0]);
    let until = s.deadlines.lock().unwrap_or_else(|e| e.into_inner()).1;
    let mut at = 0;
    let mut r = Ok(());
    while at < bytes.len() {
        let rest = &bytes[at..];
        match retrying(s, true, until, |fd| unsafe { libc::send(fd, rest.as_ptr() as *const libc::c_void, rest.len(), SEND_FLAGS) }, |n| n as usize) {
            Ok(n) => at += n,
            Err(f) => {
                r = Err(f);
                break;
            }
        }
    }
    new_tuple(&[result(r.map(|()| UNIT)), dup(a[1])])
});

builtin!(ckb_net_os_shutdown_write, |a| {
    let s = conn(a[0]);
    let r = if unsafe { libc::shutdown(fd_of(s), libc::SHUT_WR) } == 0 { Ok(UNIT) } else { Err(Fail::last()) };
    new_tuple(&[result(r), dup(a[0])])
});

builtin!(ckb_net_os_close, |a| close_sock(conn(a[0])));

builtin!(ckb_net_os_peer, |a| new_tuple(&[addr_word(&conn(a[0]).peer), dup(a[0])]));

builtin!(ckb_net_os_local_of, |a| new_tuple(&[addr_word(&conn(a[0]).local), dup(a[0])]));

// Setting deadlines changes only the connection the program holds, which
// no one else does: it is linear.
builtin!(ckb_net_os_deadlines, |a| {
    let s = conn(a[2]);
    *s.deadlines.lock().unwrap_or_else(|e| e.into_inner()) = (deadline(a[0]), deadline(a[1]));
    dup(a[2])
});

builtin!(ckb_net_os_configure, |a| {
    let size = |w: W| deadline(w).map(|n| usize::try_from(n).unwrap_or(usize::MAX));
    let o = Opts { nodelay: is_true(a[0]), keepalive: deadline(a[1]), send: size(a[2]), recv: size(a[3]) };
    let s = conn(a[4]);
    new_tuple(&[result(configure(fd_of(s), &o).map(|()| UNIT)), dup(a[4])])
});

// ── names ───────────────────────────────────────────────────────────────────

/// The addresses of `host`, from `getaddrinfo`, in its order.
fn resolve(host: Vec<u8>, port: u16) -> Result<Vec<NetAddr>, Fail> {
    let Ok(name) = std::ffi::CString::new(host) else {
        return Err(Fail::of(Kind::NoSuchHost));
    };
    let mut hints: libc::addrinfo = unsafe { std::mem::zeroed() };
    hints.ai_family = libc::AF_UNSPEC;
    hints.ai_socktype = libc::SOCK_STREAM;
    hints.ai_flags = libc::AI_ADDRCONFIG;
    let mut res: *mut libc::addrinfo = std::ptr::null_mut();
    let r = unsafe { libc::getaddrinfo(name.as_ptr(), std::ptr::null(), &hints, &mut res) };
    if r != 0 {
        return Err(match r {
            libc::EAI_NONAME => Fail::of(Kind::NoSuchHost),
            #[cfg(target_os = "linux")]
            libc::EAI_NODATA => Fail::of(Kind::NoSuchHost),
            libc::EAI_MEMORY => Fail::of(Kind::Exhausted),
            libc::EAI_SYSTEM => Fail::last(),
            _ => {
                let m = unsafe { std::ffi::CStr::from_ptr(libc::gai_strerror(r)) };
                Fail(Kind::ResolveFailed, 0, m.to_string_lossy().into_owned())
            }
        });
    }
    let mut out = Vec::new();
    let mut p = res;
    while !p.is_null() {
        let ai = unsafe { &*p };
        if !ai.ai_addr.is_null() && (ai.ai_family == libc::AF_INET || ai.ai_family == libc::AF_INET6) {
            let mut ss: libc::sockaddr_storage = unsafe { std::mem::zeroed() };
            let n = (ai.ai_addrlen as usize).min(std::mem::size_of::<libc::sockaddr_storage>());
            unsafe { std::ptr::copy_nonoverlapping(ai.ai_addr as *const u8, &mut ss as *mut _ as *mut u8, n) };
            if let Some(mut a) = from_sockaddr(&ss) {
                a.2 = port;
                if !out.contains(&a) {
                    out.push(a);
                }
            }
        }
        p = ai.ai_next;
    }
    unsafe { libc::freeaddrinfo(res) };
    if out.is_empty() { Err(Fail::of(Kind::NoSuchHost)) } else { Ok(out) }
}

builtin!(ckb_net_os_resolve, |a| {
    let host = b(a[0]).to_vec();
    let port = u16::try_from(count(a[1])).unwrap_or_else(|_| bug("a port out of range"));
    // The resolver can't be polled: it runs on the blocking pool.
    let r = crate::fiber::blocking(move || resolve(host, port));
    result(r.map(|v| list(v.iter().map(addr_word).collect())))
});

builtin!(ckb_net_os_message, |a| {
    let code = i32::try_from(count(a[0])).unwrap_or(i32::MAX);
    new_str(&io_message(&std::io::Error::from_raw_os_error(code)))
});
