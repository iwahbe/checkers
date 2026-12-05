# Networking in Checkers: the full API (draft for a `proposal` issue)

Goal: an API that a production web server can be written against. It should
need no new primitives later, and it should leave the runtime free to scale:
readiness polling now, io_uring later, many cores, hundreds of thousands of
connections. Runtime work is listed separately (§9). This draft covers the API.

## 0. Principles

1. **The same model as `std.files` and `std.proc`.** `Net` is an authority: it
   is copied on use and can be narrowed. Every socket is a linear resource,
   threaded through the calls that use it as `(result, sock)` and closed
   explicitly. Every operation is an `Io` action.
2. **A wait never holds a thread.** Each operation that waits parks its
   behaviour, as M16 parks behaviours today (§13.8).
3. **One owner per socket.** A socket is linear, so only one behaviour holds it
   at a time. The runtime needs no locks per descriptor, and a buffer is never
   shared while the kernel holds it. Reads give new `Bytes`, and writes take
   `Bytes` that are immutable. So a completion-based backend (io_uring) can
   implement the same API. Rust's io_uring runtimes have to switch to owned
   buffers to be sound ([Notes on io-uring](https://without.boats/blog/io-uring/));
   Checkers already passes buffers that way.
4. **Every failure is a value.** Running out of descriptors, memory or ports is
   an `Err` the program can handle, never `fatal`.
5. **Time limits are deadlines held by the socket**, as in Go. They are not a
   `select` with cancellation. A read that runs out of time gives
   `Err TimedOut` and hands the socket back. Nothing is cancelled, so no
   resource is left half-used.
6. **Few builtins.** The runtime does the system calls. Buffering, framing,
   parsing and policy are written in Checkers and proved.

## 1. Addresses (`std.net.addr`: Checkers, pure)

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
export let any_v6 = V6 (array.repeat 8 0) 0
export let loopback_v4 = V4 127 0 0 1
export let loopback_v6 = V6 [0,0,0,0,0,0,0,1] 0

export fn parse_ip s -> r : s~Bytes, r~Option Ip          # "10.0.0.1", "::1", "fe80::1%3"
export fn parse_socket_addr s -> r : s~Bytes, r~Option SocketAddr   # "10.0.0.1:80", "[::1]:443"
instance Display Ip                   # RFC 5952: the shortest form, lowercase
instance Display SocketAddr
```

Lemma, proved: `parse_ip` reads back what `display` writes. Addresses are
ordinary data, comparable with `==` and `Ord`.

## 2. Authority (`std.net`)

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
    Name host port      : host~Bytes, port~Option U16           # checked by name before resolving (see `dial`)
    UnixUnder dir       : dir~Bytes

# A `Net` that permits only what both `net` and `rules` permit.
export fn only rules net -> r : rules~List Rule, net~Net, r~Net
```

An operation that `Net` doesn't permit gives `Err Denied` and touches nothing.
A web server's handlers get `net.only [Connect (Name b"db.internal" (Some 5432))] net`.
Its listener gets a `Net` that may only listen. A Unix-domain socket is created
at a path in the file system, so binding one also takes an `Fs` (§3).

## 3. TCP (`std.net`, builtin)

```checkers
export abstract enum Listener          # resource
export abstract enum Conn              # resource: a TCP or Unix stream

export record ListenOpts
    backlog~Nat                        # default 1024 (clamped to SOMAXCONN)
    reuse_port~Bool                    # SO_REUSEPORT: several listeners, the kernel spreads connections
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

# Write all of `parts`, in order, with one gathered write where it can
# (writev). It waits while the peer's window is full, which is the
# backpressure. If it fails, an unknown prefix may have been sent.
export fn write parts c -> r : parts~List Bytes, c~Conn, r~Io (Result NetError Unit, Conn)

# Send `n` bytes of `f` from `offset` with sendfile(2), or by reading and
# writing where the system has no sendfile. Gives how many were sent: fewer
# only if the file ends.
export fn send_file f offset n c -> r : f~File, offset~Nat, n~Nat, c~Conn,
                                        r~Io (Result NetError Nat, File, Conn)

export fn shutdown_write c -> r : c~Conn, r~Io (Result NetError Unit, Conn)   # half-close: the peer reads its end
export fn close c -> r : c~Conn, r~Io (Result NetError Unit)
export fn peer c -> r : c~Conn, r~Io (Addr, Conn)
export fn local_of c -> r : c~Conn, r~Io (Addr, Conn)
```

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
phases: "headers within 10 s of accepting", "the response within 30 s".
A phase spans many reads, and the reader library (§6) does them all against
one `Instant`.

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

## 4. UDP (`std.net`, builtin)

```checkers
export abstract enum Udp               # resource
export fn bind_udp addr net -> r : addr~SocketAddr, net~Net, r~Io (Result NetError Udp)
export fn send_to b to u -> r : b~Bytes, to~SocketAddr, u~Udp, r~Io (Result NetError Unit, Udp)
export fn recv_from max u -> r : max~Nat, max > 0, u~Udp,
                                 r~Io (Result NetError (b~Bytes, len b <= max, SocketAddr), Udp)
export fn with_udp_deadlines d u -> r : d~Deadlines, u~Udp, r~Udp
export fn close_udp u -> r : u~Udp, r~Io (Result NetError Unit)
```

`send_to` checks each destination against `Net`'s `Connect` rules.
Multicast and connected UDP come later; they need no change to the above.

## 5. Names (`std.net`)

```checkers
# getaddrinfo, run on the blocking pool (it can't be polled). Needs `Resolve`.
export fn resolve host port net -> r : host~Bytes, port~U16, net~Net,
                                       r~Io (Result NetError (List SocketAddr))

# Checkers: check `host` against `Connect (Name …)` rules, resolve it, then
# try its addresses (IPv6 and IPv4 interleaved, RFC 8305's order) until one
# connects, all before `until`.
export fn dial host port until net -> r : host~Bytes, port~U16, until~Option Instant, net~Net,
                                          r~Io (Result NetError Conn)
```

`dial` tries one address at a time. Full Happy Eyeballs (racing attempts)
needs `future.first` (§7) and comes with it.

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

## 7. Library over the primitives (Checkers, proved)

### 7.1 Buffered reading: `std.net.reader`

```checkers
export record Reader
    conn~Conn
    buffered~Bytes                     # read but not yet consumed

export fn reader c -> r : c~Conn, r~Reader
# A line ending in "\n" (the "\r" left in); `Err TooLong` past `max` bytes.
# The memory limit against hostile peers.
export fn read_line max r -> … : max~Nat, r~Reader, …~Io (Result ReadError (Option Bytes), Reader)
export fn read_until delim max r -> …   # HTTP headers: until "\r\n\r\n"
export fn read_exactly n r -> …
export fn unwrap r -> c : r~Reader, c~(Conn, Bytes)   # the connection and what is left in the buffer
```

Each one keeps every byte it read: what it gives plus the new `buffered`
equals the old `buffered` plus what it read from the connection. That is
proved, so a framing bug can't lose bytes.

### 7.2 One class for byte streams: `std.stream`

TLS, a `Reader`, a `Conn` and a `File` should all work under one HTTP
implementation:

```checkers
export class ByteStream s
    type Error
    fn read_some max x -> r : max~Nat, max > 0, x~own s, r~Io (Result Error (b~Bytes, len b <= max), s)
    fn write parts x -> r : parts~List Bytes, x~own s, r~Io (Result Error Unit, s)
    fn close x -> r : x~own s, r~Io (Result Error Unit)
instance ByteStream Conn
instance ByteStream File
instance ByteStream TlsConn
```

Classes already take resources through `own` parameters: SPEC §9.8's
`class Wrap m` takes `mx~own m a`, so a resource type can be an instance.

### 7.3 TLS: `std.tls`

```checkers
export abstract enum TlsConn           # resource
export abstract enum ServerConfig      # certificates, keys, ALPN protocols: data, copied
export abstract enum ClientConfig      # trusted roots, ALPN

export fn server_config chain key alpn -> r : chain~List Bytes, key~Bytes, alpn~List Bytes,
                                             r~Result TlsError ServerConfig   # PEM or DER
export fn client_config roots alpn -> r : roots~Roots, alpn~List Bytes, r~Result TlsError ClientConfig
export fn accept_tls cfg c -> r : cfg~ServerConfig, c~Conn, r~Io (Result TlsError TlsConn)  # the handshake, under c's deadlines
export fn connect_tls cfg name c -> r : cfg~ClientConfig, name~Bytes, c~Conn, r~Io (Result TlsError TlsConn)
export fn alpn t -> r : t~TlsConn, r~(Option Bytes, TlsConn)            # "h2" or "http/1.1"
export fn sni t -> r : t~TlsConn, r~(Option Bytes, TlsConn)             # for virtual hosts
export fn with_tls_deadlines d t -> r : d~Deadlines, t~TlsConn, r~TlsConn
export fn close_notify t -> r : t~TlsConn, r~Io (Result TlsError Conn)  # the connection back, for close
```

A certificate can change while the server runs: a new `ServerConfig` is a
value in a cown, read on each accept. Which engine implements TLS is an open
choice (§10).

## 8. Concurrency additions a server needs

### 8.1 `future.first`: wait for any one of several futures

```checkers
# Wait until one of `fs` is filled: its index and value. The others stay
# filled or pending, and can be joined later. No resources: a future that
# holds a resource is joined exactly once (E0405 here).
export fn first fs -> r : fs~(l~List (Future a), l != []), r~Io (i~Nat, i < len fs, a)
```

This needs no cancellation, so it keeps §8.6's "only wait for a future".
It gives:
- **A limit on connections:** keep the futures of the open connections.
  At the limit, `first` waits for one to finish before the next `accept`.
- **Graceful shutdown:** the accept loop and a signal waiter race. The
  winner stops the other with a `Stopper`.
- Happy Eyeballs in `dial`.

### 8.2 Signals: `std.proc`

```checkers
export abstract enum Signals          # resource
export enum Signal
    Interrupt                         # SIGINT
    Terminate                         # SIGTERM
    Hangup                            # SIGHUP
    User1                             # SIGUSR1
    User2                             # SIGUSR2
export fn signals which p -> r : which~List Signal, p~Proc, r~Io (Result IoError Signals)
export fn next_signal s -> r : s~Signals, r~Io (Signal, Signals)      # parks until one arrives
export fn close_signals s -> r : s~Signals, r~Io Unit
```

The runtime catches the signals, sets SIGPIPE to ignored at startup (a write
to a closed peer is then `Err Reset`, not death), and wakes the parked
behaviour.

### 8.3 Shared state that holds resources (an open question)

A cown can't hold a resource (E0405). A client connection pool (to a
database, an upstream HTTP server) keeps idle `Conn`s that many behaviours
share. One way to do it today: a behaviour of its own owns the pool and
serves requests over futures. That needs a request queue it can wait on,
which is a channel, and Checkers has none. Either:
- (a) add a channel primitive: a resource for the receiving end, a copyable
  sending end; receiving parks; or
- (b) let a cown hold resources if the cown itself is a resource, closed
  explicitly, with copyable handles that can't outlive it.

Without one of these, a server can't keep pooled outbound connections.

## 9. Sketch: a server

```checkers
partial fn serve l stop limit open handler sched -> r : … r~Io Unit
    do
        open <- if len open < limit then pure open else drop_first open
        (got, l) <- net.accept l
        match got
            Ok (Accepted conn peer) ->
                do
                    f <- future.fork sched (handler conn peer)
                    serve l stop limit (f :: open) handler sched
            Err Exhausted -> do                      # out of descriptors: back off, keep serving
                time.sleep clock (time.millis 10)
                serve l stop limit open handler sched
            Err Stopped -> do                        # shutdown: drain
                net.close_listener l
                future.join_all open                 # a library function
            Err _ -> serve l stop limit open handler sched

partial fn handle conn peer clock -> r : …, r~Io Unit
    do
        t <- time.now clock
        let rd = reader (net.with_deadlines (Deadlines (Some (time.add t (secs 10)))
                                                       (Some (time.add t (secs 30)))) conn)
        (head, rd) <- reader.read_until b"\r\n\r\n" 16384 rd
        …                                            # parse (pure, proved), respond with `write`
        let (conn, _) = reader.unwrap rd
        net.close conn
        pure ()
```

`main` takes a `Listener`, forks `serve`, and waits for `next_signal` on
`[Terminate, Interrupt]`. When one arrives it calls `stop` and joins `serve`.

For several cores, either one accept loop forks onto the pool, or there is
one `reuse_port` listener per core, each with its own loop.

## 10. What the runtime must do for this to scale (not API)

What I found in the code:

| Today | Needed |
|---|---|
| Each behaviour stack: a 256 MiB `mmap` plus an `mprotect` guard, 2 memory mappings (`rt/src/fiber.rs:21,56`). Linux allows 65530 by default (`vm.max_map_count`), so about 32k parked behaviours, then `fatal`. | Prologue stack-limit checks (Cranelift's stack limit) in place of the guard page, so many stacks fit in one mapping; a smaller reservation for behaviours. |
| One poller thread. Each wait adds the descriptor with `epoll_ctl` and deletes it after, under one global `Mutex<HashMap>` (`rt/src/poll.rs:133-176`). | Register each socket once, edge-triggered, when it is created, with its state kept per descriptor (as Go's `pollDesc`). Idle workers poll, so a wakeup skips the hop through a poller thread. |
| A timerfd for each sleep; failing to create one is `fatal` (`poll.rs:207`). | One timer heap or wheel for all deadlines and sleeps, with one timerfd or the `epoll_wait` timeout. |
| One shared ready queue (`rt/src/sched.rs`). | Each worker gets its own queue, with stealing. |
| A thread for each waiting blocking call, with no limit (`rt/src/blocking.rs`). | A limit (resolution under load). |
| SIGPIPE at the default (kills the process). | Ignored at startup. |
| — | Later: io_uring on Linux. The API doesn't change (§0.3). |

None of these changes the language; they can go in parallel with the API.

## 11. Open choices (for Ian)

1. **`Conn` a type of its own, with a `ByteStream` class (this draft), or `Conn` = `File`** as every other byte stream is today (§8.4, #611). If `File`, the socket operations (deadlines, shutdown, peer) would take a `File` and fail on one that isn't a socket.
2. **Deadlines held by the socket (this draft), or a deadline argument on each operation.** An argument is more explicit. The deadline set once is what a reader or TLS layer can work with without passing it through every call.
3. **`read_some` gives empty `Bytes` at the end** (like `files.read_some`), or an enum `Data b | Ended`.
4. **TLS engine:**
   - (a) rustls in the runtime: a new dependency, audited, the fastest route;
   - (b) TLS in Checkers over a crypto core in Rust: can be proved, a lot of work;
   - (c) no TLS in `std` at first: end it at a proxy, serve over `Unix` or plain TCP.
5. **Shared resources (§8.3):** a channel primitive, cowns that are resources, or later.
6. **Where it lives:** `std.net` in `std`, which reverses §16.3's "networking waits for a program". HTTP/1.1 (and #757's HPACK) as `std.http`, or a package.
7. **Narrowing `Net` (§2):** the rule language in this draft, or only `listen_only` / `connect_only`.
8. **A warning for a `when` body that waits on the network** while holding cowns (§13.8: a parked behaviour keeps them, so one slow peer stalls every behaviour on those cowns).
