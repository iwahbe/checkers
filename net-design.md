# Networking in Checkers: `std.net` (draft for a `proposal` issue)

Goal: TCP primitives that a production web server can be written against.
They should need no change later, and they should not constrain how the
runtime implements them.

Out of scope here, each its own task: narrowing `Net`; Unix-domain sockets;
UDP; TLS; HTTP.

## 0. Principles

1. **The same model as `std.files` and `std.proc`.** `Net` is the authority
   to use the network, from `System`. Every socket is a linear resource,
   threaded through the calls that use it as `(result, sock)` and closed
   explicitly. Every operation is an `Io` action.
2. **A wait never holds a thread.** An operation that waits parks its
   behaviour, as every wait does (§13.8).
3. **One owner per socket, and buffers passed by value.** A socket is linear,
   so only one behaviour holds it at a time. Reads give new `Bytes`, and
   writes take `Bytes` that are immutable, so no buffer is ever shared with
   an operation in progress. Rust's io_uring runtimes have to move to owned
   buffers to be sound
   ([Notes on io-uring](https://without.boats/blog/io-uring/)). Because no
   buffer is ever lent, any implementation can serve this API, whether it
   waits for readiness or for completion.
4. **Every failure is a value.** Running out of descriptors, memory or ports
   is an `Err` the program can handle, and never ends the program.
5. **Time limits are deadlines held by the socket**, as in Go. They are not a
   `select` with cancellation. An operation that waits past its deadline
   gives `Err TimedOut` and hands the socket back, still usable. Nothing is
   cancelled, so linearity holds. A deadline bounds a whole phase, however
   slowly the bytes arrive.
6. **The API is the system calls; the rest is Checkers.** Buffering, framing
   and parsing are ordinary code over `Bytes`, which is already a `Seq U8`
   that `std.parse` reads.

## 1. Addresses (Checkers, pure)

```checkers
export enum Ip
    V4 b      : b~(x~Bytes, len x == 4)                # in network order: 10.0.0.1 is [10, 0, 0, 1]
    V6 b zone : b~(x~Bytes, len x == 16), zone~U32     # zone: the interface of a link-local address, 0 for none

export record SocketAddr
    ip~Ip
    port~U16

export fn v4 a b c d -> r : a~U8, b~U8, c~U8, d~U8, r~Ip                  # v4 127 0 0 1
export fn v6 groups -> r : groups~(g~List U16, len g == 8), r~Ip           # v6 [0, 0, 0, 0, 0, 0, 0, 1]
export let any_v4 = v4 0 0 0 0
export let loopback_v4 = v4 127 0 0 1
export let any_v6 = v6 [0, 0, 0, 0, 0, 0, 0, 0]
export let loopback_v6 = v6 [0, 0, 0, 0, 0, 0, 0, 1]

export fn parse_ip s -> r : s~Bytes, r~Option Ip                     # "10.0.0.1", "::1", "fe80::1%3"
export fn parse_socket_addr s -> r : s~Bytes, r~Option SocketAddr    # "10.0.0.1:80", "[::1]:443"
instance Display Ip                   # RFC 5952: the shortest form, lowercase
instance Display SocketAddr
```

Both kinds of address are their bytes, as they go on the wire: 4 for IPv4,
16 for IPv6. Go's `netip.Addr` and Rust's `Ipv4Addr`/`Ipv6Addr` store them
the same way. `v4` and `v6` build them from the usual notation, dotted
octets for IPv4 and eight 16-bit groups for IPv6. A zone goes with the IPv6
address, as in Go's `netip.Addr`. Lemma, proved: `parse_ip` reads back what
`display` writes. Addresses are ordinary data, comparable with `==` and
`Ord`.

## 2. Connections

```checkers
export abstract enum Listener          # resource
export abstract enum Conn              # resource: a TCP connection

export record ListenOpts
    backlog~Nat        # connections the system may hold that `accept` hasn't taken yet; the system may lower it
    reuse_port~Bool    # several listeners on one address, in this program or others; the system spreads connections among them
    v6_only~Bool       # an IPv6 listener refuses IPv4 peers
export let listen_defaults = ListenOpts 1024 False False

# Listen on `addr`. A port whose earlier connections are still closing can
# be listened on again at once.
export fn listen addr opts net -> r : addr~SocketAddr, opts~ListenOpts, net~Net,
                                      r~Io (Result NetError Listener)

export record Accepted
    conn~Conn
    peer~SocketAddr

# The next connection. It waits until one arrives or a `Stopper` stops it.
# `Err Exhausted` and `Err Aborted` leave the listener usable: back off or
# retry.
export fn accept l -> r : l~Listener, r~Io (Result NetError Accepted, Listener)

export fn local l -> r : l~Listener, r~Io (SocketAddr, Listener)        # the port chosen for port 0
export fn close_listener l -> r : l~Listener, r~Io (Result NetError Unit)

# Connect to `addr`. It waits for the connection to be made, up to `until`
# (there is no socket yet to hold a deadline).
export fn connect addr until net -> r : addr~SocketAddr, until~Option Instant, net~Net,
                                        r~Io (Result NetError Conn)

# At most `max` bytes, waiting until at least one is there. Empty only when
# the peer has finished sending (it shut down its sending side, or closed).
export fn read_some max c -> r : max~Nat, max > 0, c~Conn,
                                 r~Io (Result NetError (b~Bytes, len b <= max), Conn)

# Write all of `b`. It waits while the peer isn't taking data, which is the
# backpressure. If it fails, an unknown prefix of `b` may have been sent.
export fn write b c -> r : b~Bytes, c~Conn, r~Io (Result NetError Unit, Conn)

# Stop sending: the peer reads the end of the stream, and this side can
# still read.
export fn shutdown_write c -> r : c~Conn, r~Io (Result NetError Unit, Conn)
export fn close c -> r : c~Conn, r~Io (Result NetError Unit)
export fn peer c -> r : c~Conn, r~Io (SocketAddr, Conn)
export fn local_of c -> r : c~Conn, r~Io (SocketAddr, Conn)
```

**Why `Conn` is not a `Seq U8`.** `Seq.uncons` is a pure, total function
whose result is smaller (§5.3, §9.8). Reading a socket is an action (§8.1:
no call performs an effect), it can wait forever, and a stream has no size
that gets smaller. So a program reads chunks with `read_some` and parses the
`Bytes` it has (a `Seq U8`) with `std.parse`. A parse that needs more input
reads again (§6).

### 2.1 Deadlines

A connection holds a read deadline and a write deadline, both absolute
`Instant`s from `std.time`. A read or write that waits past its deadline
gives `Err TimedOut` and hands the connection back, still usable (for
instance, to send `408 Request Timeout`). Setting a deadline changes only
the value the program holds, so it is pure, as `files.within` is:

```checkers
export record Deadlines
    read~Option Instant
    write~Option Instant
export let no_deadlines = Deadlines None None

export fn with_deadlines d c -> r : d~Deadlines, c~Conn, r~Conn
```

The deadlines are absolute, not durations, because a server's limits apply
to whole phases: "headers within 10 s of accepting", "the response within
30 s". A per-read timeout would let a peer that sends one byte at a time
hold a connection forever. A new connection, accepted or connected, has
`no_deadlines`.

A listener has no deadline. What ends a wait in `accept` is a `Stopper`
(§2.2).

### 2.2 Stopping from another behaviour

A server must be able to stop a listener waiting in `accept`, or a
connection waiting on a slow peer, from elsewhere (on shutdown, or from an
admin endpoint). `std.proc`'s `Killer` already does this for children:

```checkers
export abstract enum Stopper           # an ordinary value: copied, kept in cowns, sent anywhere

export fn stopper l -> r : l~Listener, r~Io (Listener, Stopper)
export fn conn_stopper c -> r : c~Conn, r~Io (Conn, Stopper)

# The operation waiting now, and every later one, gives `Err Stopped`. The
# owner still closes the socket. It does nothing once the socket is closed.
export fn stop s -> r : s~Stopper, r~Io Unit
```

Like a deadline, this ends a wait without cancelling it: the owner gets the
socket back with an error.

### 2.3 Options

```checkers
export record ConnOpts
    nodelay~Bool                       # small writes go out at once, not held to be combined (Nagle's algorithm off)
    keepalive~Option Duration          # probe an idle peer after this long, to find one that is gone
    send_buffer~Option Nat             # the system's buffer for data not yet sent; None: the system's default
    recv_buffer~Option Nat             # the system's buffer for data not yet read
export let conn_defaults = ConnOpts True (Some (time.secs 15)) None None   # Go's defaults
export fn configure o c -> r : o~ConnOpts, c~Conn, r~Io (Result NetError Unit, Conn)
```

Accepted and connected sockets start with `conn_defaults`.

## 3. Names

```checkers
# The addresses of `host`, from the system's resolver (as configured: its
# hosts file, DNS).
export fn resolve host port net -> r : host~Bytes, port~U16, net~Net,
                                       r~Io (Result NetError (List SocketAddr))

# Checkers: resolve `host`, then try its addresses in RFC 8305's order
# (IPv6 and IPv4 interleaved), one at a time, until one connects, all
# before `until`.
export fn dial host port until net -> r : host~Bytes, port~U16, until~Option Instant, net~Net,
                                          r~Io (Result NetError Conn)
```

## 4. Errors

`NetError` is a plain enum, not abstract like `IoError`, because servers act
on the kind of error:

```checkers
export enum NetError
    TimedOut                  # a deadline passed
    Stopped                   # a Stopper stopped it
    Denied                    # the system forbids it (a privileged port, say)
    Refused                   # nothing listens at the address
    Reset                     # the peer went away
    Aborted                   # the peer gave up before `accept` took the connection: retry
    Unreachable               # no route to the network or host
    AddrInUse                 # something already listens at the address
    AddrUnavailable           # the address isn't this machine's
    Exhausted                 # out of descriptors or memory: back off
    NoSuchHost                # the resolver found no address for the name
    ResolveFailed reason      : reason~String     # the resolver failed (perhaps for now)
    Other code                : code~Nat          # a system error this list doesn't name
export fn describe e -> s : e~NetError, s~String
```

## 5. Sketch: an accept loop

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
```

**What runs in parallel.** `future.fork` schedules the handler as a
behaviour of its own and returns at once, so the loop goes straight back to
`accept`. Handlers run in parallel with each other and with the loop, on
every thread. Accepting is one behaviour, so connections are taken one at a
time, as Go's `Serve` loop takes them. That is enough as long as taking a
connection costs less than serving it. When it doesn't, use one listener per
core with `reuse_port`, each with its own loop. `serve` calls itself in tail
position, so it runs in constant stack (§14). A waiting `accept` holds no
cowns, so it blocks no one.

## 6. Sketch: reading a request's head

```checkers
# Read until `stop` appears, at most `max` bytes, before the connection's
# read deadline. The program's own buffering: what was read past `stop` is
# returned with the head. `find` (the first index of `stop`) is a few lines
# over `bytes.matches_at`.
partial fn read_until stop max got c -> r : …, r~Io (Result NetError (Option (Bytes, Bytes)), Conn)
    match find stop got
        Some i -> pure (Ok (Some (bytes.slice got 0 i, bytes.slice got i (len got))), c)
        None   ->
            if len got >= max then pure (Ok None, c) else
                do
                    (chunk, c) <- net.read_some 4096 c
                    match chunk
                        Ok b  -> if len b == 0 then pure (Ok None, c) else read_until stop max (got ++ b) c
                        Err e -> pure (Err e, c)
```

## 7. Open choices (for Ian)

1. **`read_some` gives empty `Bytes` at the end** (as `files.read_some` does), or an enum `Data b | Ended`.
2. **Where it lives:** `std.net` in `std`, which reverses SPEC §16.3's "networking waits for a program that needs it".
3. **A warning for a `when` body that waits on the network** while holding cowns. A parked behaviour keeps them (§13.8), so one slow peer stalls every behaviour waiting on those cowns.
