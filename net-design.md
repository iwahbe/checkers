# Networking in Checkers: `std.net` (draft for a `proposal` issue)

Goal: socket primitives that a production web server can be written against.
They should need no change later, and they should leave the runtime free to
scale: readiness polling now, io_uring later, many cores, hundreds of
thousands of connections.

Out of scope here, each its own task: TLS; HTTP; vectored writes and
`sendfile`; waiting for the first of several futures; signals; shared state
that holds resources.

## 0. Principles

1. **The same model as `std.files` and `std.proc`.** `Net` is an authority:
   it is copied on use and can be narrowed. Every socket is a linear
   resource, threaded through the calls that use it as `(result, sock)` and
   closed explicitly. Every operation is an `Io` action.
2. **A wait never holds a thread.** Each operation that waits parks its
   behaviour, as M16 parks behaviours today (§13.8).
3. **One owner per socket.** A socket is linear, so only one behaviour holds
   it at a time. The runtime needs no locks per descriptor, and a buffer is
   never shared while the kernel holds it. Reads give new `Bytes`, and writes
   take `Bytes` that are immutable. So a completion-based backend (io_uring)
   can implement the same API. Rust's io_uring runtimes have to switch to
   owned buffers to be sound
   ([Notes on io-uring](https://without.boats/blog/io-uring/)); Checkers
   already passes buffers that way.
4. **Every failure is a value.** Running out of descriptors, memory or ports
   is an `Err` the program can handle, never `fatal`.
5. **Time limits are deadlines held by the socket**, as in Go. They are not a
   `select` with cancellation. A read that runs out of time gives
   `Err TimedOut` and hands the socket back. Nothing is cancelled, so no
   resource is left half-used.
6. **Only the system calls are builtins.** Buffering, framing and parsing are
   ordinary Checkers over `Bytes`, which is already a `Seq U8` that
   `std.parse` reads.

## 1. Addresses (Checkers, pure)

```checkers
export enum Ip
    V4 a b c d       : a~U8, b~U8, c~U8, d~U8
    V6 parts scope   : parts~(p~Array U16, len p == 8), scope~U32   # scope: the zone index, 0 for none

export record SocketAddr
    ip~Ip
    port~U16

export enum Addr                      # what a listener or a connection is bound to
    Inet a        : a~SocketAddr
    Unix path     : path~Bytes        # a Unix-domain socket (behind a proxy, say)

export let any_v4 = V4 0 0 0 0
export let loopback_v4 = V4 127 0 0 1
export let any_v6 = …                 # ::
export let loopback_v6 = …            # ::1

export fn parse_ip s -> r : s~Bytes, r~Option Ip                     # "10.0.0.1", "::1", "fe80::1%3"
export fn parse_socket_addr s -> r : s~Bytes, r~Option SocketAddr    # "10.0.0.1:80", "[::1]:443"
instance Display Ip                   # RFC 5952: the shortest form, lowercase
instance Display SocketAddr
```

Lemma, proved: `parse_ip` reads back what `display` writes. Addresses are
ordinary data, comparable with `==` and `Ord`.

## 2. Authority

`Net` is already in `System` (`stdlib/system.ck`). It can be narrowed the way
`files.within` narrows `Fs`. Narrowing touches nothing and never fails, so it
is pure:

```checkers
export enum Rule
    Listen on       : on~Pattern          # may bind and listen here
    Connect to      : to~Pattern          # may connect (TCP) or send (UDP) here
    Resolve                               # may look up names

export enum Pattern
    AnyAddr
    Subnet ip bits port : ip~Ip, bits~Nat, port~Option U16    # 10.0.0.0/8, any port or one
    Name host port      : host~Bytes, port~Option U16           # checked by name before resolving (`dial`)
    UnixUnder dir       : dir~Bytes

# A `Net` that permits only what both `net` and `rules` permit.
export fn only rules net -> r : rules~List Rule, net~Net, r~Net
```

An operation that `Net` doesn't permit gives `Err Denied` and touches
nothing. A server's handlers get `net.only [Connect (Name b"db.internal" (Some 5432))] net`.
Its listener gets a `Net` that may only listen. A Unix-domain socket is
created at a path in the file system, so binding one also takes an `Fs`.

## 3. TCP and Unix streams (builtin)

```checkers
export abstract enum Listener          # resource
export abstract enum Conn              # resource: a TCP or Unix-domain stream

export record ListenOpts
    backlog~Nat                        # default 1024 (clamped to SOMAXCONN)
    reuse_port~Bool                    # SO_REUSEPORT: a listener per core, the kernel spreads connections
    v6_only~Bool                       # an IPv6 listener refuses IPv4-mapped peers
export let listen_defaults = ListenOpts 1024 False False   # SO_REUSEADDR is always on, as Go, Tokio and Eio do

export fn listen addr opts net -> r : addr~SocketAddr, opts~ListenOpts, net~Net,
                                      r~Io (Result NetError Listener)
export fn listen_unix path opts fs net -> r : path~Bytes, opts~ListenOpts, fs~Fs, net~Net,
                                              r~Io (Result NetError Listener)

export record Accepted
    conn~Conn
    peer~Addr

# The next connection. It waits (parks) until one arrives, the listener's
# deadline passes, or a `Stopper` stops it. `Err Exhausted` (no descriptors
# or memory left) and `Err Aborted` (the peer gave up before the accept)
# leave the listener usable: back off or retry.
export fn accept l -> r : l~Listener, r~Io (Result NetError Accepted, Listener)

export fn local l -> r : l~Listener, r~Io (Addr, Listener)        # the port chosen for port 0
export fn close_listener l -> r : l~Listener, r~Io (Result NetError Unit)

# Connect to one address. It waits for the handshake, up to the deadline
# given (connecting has no socket yet to hold one).
export fn connect addr until net -> r : addr~Addr, until~Option Instant, net~Net,
                                        r~Io (Result NetError Conn)

# At most `max` bytes, waiting until at least one is there. Empty only when
# the peer has finished sending (it shut down its write side, or closed).
export fn read_some max c -> r : max~Nat, max > 0, c~Conn,
                                 r~Io (Result NetError (b~Bytes, len b <= max), Conn)

# Write all of `b`. It waits while the peer's window is full, which is the
# backpressure. If it fails, an unknown prefix may have been sent.
export fn write b c -> r : b~Bytes, c~Conn, r~Io (Result NetError Unit, Conn)

export fn shutdown_write c -> r : c~Conn, r~Io (Result NetError Unit, Conn)   # half-close: the peer reads its end
export fn close c -> r : c~Conn, r~Io (Result NetError Unit)
export fn peer c -> r : c~Conn, r~Io (Addr, Conn)
export fn local_of c -> r : c~Conn, r~Io (Addr, Conn)
```

**Why `Conn` is not a `Seq U8`.** `Seq.uncons` is a pure, total function
whose result is smaller (§5.3, §9.8). Reading a socket is an action (§8.1:
no call performs an effect), it can wait forever, and a stream has no size
that gets smaller. So a program reads chunks with `read_some`, then parses
the `Bytes` it has (a `Seq U8`) with `std.parse`. A parse that needs more
input reads again. Buffering is a few lines of the program's own (or of an
HTTP library), not a primitive.

### 3.1 Deadlines

A socket holds a read deadline and a write deadline (Go's
`SetReadDeadline`/`SetWriteDeadline`). Both are absolute `Instant`s from
`std.time`. An operation that waits past its deadline gives `Err TimedOut`
and hands the socket back, still usable. Setting a deadline only changes the
value the program holds, so it is pure, as `files.within` is:

```checkers
export record Deadlines
    read~Option Instant
    write~Option Instant
export let no_deadlines = Deadlines None None

export fn with_deadlines d c -> r : d~Deadlines, c~Conn, r~Conn
export fn with_accept_deadline t l -> r : t~Option Instant, l~Listener, r~Listener
```

Absolute deadlines, not durations, because a server's limits are on whole
phases: "headers within 10 s of accepting", "the response within 30 s". A
phase spans many reads, and they are all checked against one `Instant`
without recomputing a timeout before each read.

### 3.2 Stopping from another behaviour

A server must be able to stop a listener blocked in `accept`, or a
connection waiting on a slow peer, from elsewhere (on shutdown, or from an
admin endpoint). `std.proc`'s `Killer` already does this for children:

```checkers
export abstract enum Stopper           # an ordinary value: copied, kept in cowns, sent anywhere

export fn stopper l -> r : l~Listener, r~Io (Listener, Stopper)
export fn conn_stopper c -> r : c~Conn, r~Io (Conn, Stopper)

# The operation waiting now, and every later one, gives `Err Stopped`. The
# owner still closes the socket. It does nothing if the socket is closed.
export fn stop s -> r : s~Stopper, r~Io Unit
```

Like a deadline, this ends a wait without cancelling it: the owner gets the
socket back with an error, so linearity still holds.

### 3.3 Socket options

```checkers
export record ConnOpts
    nodelay~Bool                       # TCP_NODELAY; default True, as Go
    keepalive~Option Duration          # TCP keepalive idle time; default Some 15 s, as Go
    send_buffer~Option Nat             # SO_SNDBUF
    recv_buffer~Option Nat             # SO_RCVBUF
export let conn_defaults = …
export fn configure o c -> r : o~ConnOpts, c~Conn, r~Io (Result NetError Unit, Conn)
```

Accepted and connected sockets start with `conn_defaults`.

## 4. UDP (builtin)

```checkers
export abstract enum Udp               # resource
export fn bind_udp addr net -> r : addr~SocketAddr, net~Net, r~Io (Result NetError Udp)
export fn send_to b to u -> r : b~Bytes, to~SocketAddr, u~Udp, r~Io (Result NetError Unit, Udp)
export fn recv_from max u -> r : max~Nat, max > 0, u~Udp,
                                 r~Io (Result NetError (b~Bytes, len b <= max, SocketAddr), Udp)
export fn with_udp_deadlines d u -> r : d~Deadlines, u~Udp, r~Udp
export fn udp_stopper u -> r : u~Udp, r~Io (Udp, Stopper)
export fn close_udp u -> r : u~Udp, r~Io (Result NetError Unit)
```

`send_to` checks each destination against `Net`'s `Connect` rules.
Multicast and connected UDP come later; they need no change to the above.

## 5. Names

```checkers
# getaddrinfo, run on the blocking pool (it can't be polled). Needs `Resolve`.
export fn resolve host port net -> r : host~Bytes, port~U16, net~Net,
                                       r~Io (Result NetError (List SocketAddr))

# Checkers: check `host` against `Connect (Name …)` rules, resolve it, then
# try its addresses in order (IPv6 and IPv4 interleaved, RFC 8305's order)
# until one connects, all before `until`.
export fn dial host port until net -> r : host~Bytes, port~U16, until~Option Instant, net~Net,
                                          r~Io (Result NetError Conn)
```

## 6. Errors

`NetError` is a plain enum, not abstract like `IoError`, because servers act
on the kind of error:

```checkers
export enum NetError
    TimedOut                  # a deadline passed
    Stopped                   # a Stopper stopped it
    Denied                    # `Net` forbids it, or the system does (EACCES, EPERM)
    Refused                   # ECONNREFUSED
    Reset                     # ECONNRESET, EPIPE: the peer went away
    Aborted                   # ECONNABORTED on accept: retry
    Unreachable               # ENETUNREACH, EHOSTUNREACH
    AddrInUse                 # EADDRINUSE
    AddrUnavailable           # EADDRNOTAVAIL
    Exhausted                 # EMFILE, ENFILE, ENOBUFS, ENOMEM: back off
    NoSuchHost                # name resolution found nothing
    ResolveFailed reason      : reason~String     # the resolver failed (temporarily, say)
    Other code                : code~Nat          # an errno this list doesn't name
export fn describe e -> s : e~NetError, s~String
```

## 7. Sketch: an accept loop

```checkers
partial fn serve l handler clock sched -> r : l~Listener, …, r~Io Unit
    do
        (got, l) <- net.accept l
        match got
            Ok (Accepted conn peer) ->
                do
                    _ <- future.fork sched (handler conn peer)
                    serve l handler clock sched
            Err Exhausted ->                         # out of descriptors: back off, keep serving
                do
                    time.sleep clock (time.millis 10)
                    serve l handler clock sched
            Err Stopped -> do                        # stopped from elsewhere
                _ <- net.close_listener l
                pure ()
            Err _ -> serve l handler clock sched

# Read until `stop` appears, at most `max` bytes, against the connection's
# deadlines. A program's own buffering: what is read past `stop` is returned.
# `find` (the first index of `stop`) is a few lines over `bytes.matches_at`.
partial fn read_until stop max got c -> r : …, r~Io (Result NetError (Option (Bytes, Bytes)), Conn)
    match find stop got
        Some i -> pure (Ok (Some (bytes.slice got 0 i, bytes.slice got i (len got))), c)
        None   ->
            if len got >= max then pure (Ok None, c) else
                do
                    (chunk, c) <- net.read_some 4096 c
                    match chunk
                        Ok b   -> if len b == 0 then pure (Ok None, c) else read_until stop max (got ++ b) c
                        Err e  -> pure (Err e, c)
```

For several cores, either one accept loop forks onto the pool, or there is
one `reuse_port` listener per core, each with its own loop.

## 8. What the runtime must do for these builtins

| Today | Needed for sockets |
|---|---|
| Each wait adds the descriptor to the poller with `epoll_ctl` and deletes it after, under one global `Mutex<HashMap>`, served by one poller thread (`rt/src/poll.rs:133-176`). | Register each socket once, edge-triggered, when it is created, with its state kept per descriptor (as Go's `pollDesc`); idle workers poll. |
| A timerfd for each sleep; failing to create one is `fatal` (`poll.rs:207`). | One timer heap or wheel for every socket's deadlines, with one timerfd or the `epoll_wait` timeout. |
| SIGPIPE at the default (a write to a closed peer kills the process). | Ignored at startup, so the write gives `Err Reset`. |
| `fatal` when the system runs out (stacks, timers). | `Err Exhausted` from `accept`, `connect` and `bind_udp`. |
| — | `resolve` on the blocking pool, with a limit on its threads. |
| — | Later: io_uring on Linux. The API doesn't change (§0.3). |

Not specific to networking, but they decide how many connections a server
holds: each behaviour's stack is two memory mappings (about 32k parked
behaviours under Linux's default `vm.max_map_count`, `rt/src/fiber.rs:21,56`),
and every thread shares one ready queue (`rt/src/sched.rs`).

## 9. Open choices (for Ian)

1. **`Conn` a type of its own (this draft), or `Conn` = `File`**, as every other byte stream is today (§8.4, #611). If `File`, the socket operations (deadlines, shutdown, peer, stop) would take a `File` and fail on one that isn't a socket. In exchange `files.read_line` and friends would work on sockets.
2. **Deadlines held by the socket (this draft), or a deadline argument on each operation.** An argument is more explicit. A deadline set once is what a library layered on a `Conn` (TLS, HTTP) can work with without passing it through every call.
3. **`read_some` gives empty `Bytes` at the end** (as `files.read_some` does), or an enum `Data b | Ended`.
4. **Where it lives:** `std.net` in `std`, which reverses SPEC §16.3's "networking waits for a program that needs it".
5. **Narrowing `Net` (§2):** the rule language in this draft, or only `listen_only` / `connect_only`.
6. **A warning for a `when` body that waits on the network** while holding cowns. A parked behaviour keeps them (§13.8), so one slow peer stalls every behaviour waiting on those cowns.
