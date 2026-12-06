# net.ck — TCP connections (SPEC §8.4). `Net` is the authority to use the
# network (copied on use); a `Listener` and a `Conn` are resources, threaded
# through the calls that use them as `(result, socket)` and closed
# explicitly. A wait holds no thread: its behaviour parks until the socket is
# ready, its deadline passes, or a `Stopper` stops it (§13.8). Every failure
# is a `NetError`, and the socket comes back, still usable.
module std.net

import std.io (Io)
import std.system (Net)
import std.time (Instant, Duration)
import std.array
import std.list
import std.string (Display, display, from_chars)

# ── Addresses ────────────────────────────────────────────────────────────────

# An IP address, as its bytes go on the wire.
export enum Ip
    V4 b      : b~(x~Bytes, len x == 4)                 # in network order: 10.0.0.1 is [10, 0, 0, 1]
    V6 b zone : b~(x~Bytes, len x == 16), zone~U32      # zone: the interface of a link-local address, 0 for none

# An IP address and a port.
export record SocketAddr
    ip~Ip
    port~U16

# The IPv4 address of four octets: `v4 [127, 0, 0, 1]`.
export fn v4 octets -> r : octets~(o~List U8, list.length o == 4), r~Ip
    V4 (array.from_list octets)

# The IPv6 address of eight 16-bit groups, with zone 0:
# `v6 [0, 0, 0, 0, 0, 0, 0, 1]`.
export fn v6 groups -> r : groups~(g~List U16, list.length g == 8), r~Ip
    V6 (array.from_list (group_bytes groups)) 0

# Each group's two bytes, the high one first.
fn group_bytes gs -> bs : gs~List U16, bs~List U8, list.length bs == 2 * list.length gs
    match gs
        []        -> []
        g :: rest -> (g / 256) :: (g % 256) :: group_bytes rest

# Every IPv4 address: what a listener takes to listen on all of them.
export let ANY_V4 = v4 [0, 0, 0, 0]
# This machine, over IPv4.
export let LOOPBACK_V4 = v4 [127, 0, 0, 1]
# Every IPv6 address.
export let ANY_V6 = v6 [0, 0, 0, 0, 0, 0, 0, 0]
# This machine, over IPv6.
export let LOOPBACK_V6 = v6 [0, 0, 0, 0, 0, 0, 0, 1]

# The address that `s` writes: IPv4 in dotted decimal (`10.0.0.1`, each
# number without leading zeros), or IPv6 as RFC 4291 writes it (`::1`,
# `fe80::1%3`, `::ffff:10.0.0.1`), its hexadecimal digits in either case,
# with a zone's number after `%`. `parse_ip_display` says it reads back what
# `display` writes.
export fn parse_ip s -> r : s~Bytes, r~Option Ip
    ip_of (array.to_list s)

# The address and port that `s` writes: `10.0.0.1:80`, or `[::1]:443` with
# the IPv6 address in brackets.
export fn parse_socket_addr s -> r : s~Bytes, r~Option SocketAddr
    socket_addr_of (array.to_list s)

# RFC 5952's form: IPv4 in dotted decimal; IPv6 in lowercase hexadecimal
# without leading zeros, the longest run of two or more zero groups (the
# first of the longest) written `::`, an IPv4-mapped address with its IPv4
# address in dotted decimal (`::ffff:10.0.0.1`), and a zone other than 0
# after `%`.
instance Display Ip
    fn display ip os
        from_chars (ip_text ip)

# `10.0.0.1:80`, or `[::1]:443`.
instance Display SocketAddr
    fn display a os
        from_chars (socket_addr_text a)

# IPv4 addresses before IPv6 ones; then by their bytes, then by zone.
instance Ord Ip
    transparent fn le x y
        match x
            V4 a   ->
                match y
                    V4 b   -> Ord.le a b
                    V6 _ _ -> True
            V6 a z ->
                match y
                    V4 _   -> False
                    V6 b w -> Ord.le a b and (not (Ord.le b a) or z <= w)
    lemma trans x y z
        proof
            match x
                V4 a   ->
                    match y
                        V4 b   ->
                            match z
                                V4 c   -> have Ord.trans a b c
                                V6 _ _ -> auto
                        V6 _ _ -> auto
                V6 a u ->
                    match y
                        V4 _   -> auto
                        V6 b v ->
                            match z
                                V4 _   -> auto
                                V6 c w ->
                                    have Ord.trans a b c
                                    if Ord.le c a
                                        have Ord.trans b c a
                                        have Ord.trans c a b
                                    else
                                        auto
    lemma total x y
        proof
            match x
                V4 a   ->
                    match y
                        V4 b   -> have Ord.total a b
                        V6 _ _ -> auto
                V6 a u ->
                    match y
                        V4 _   -> auto
                        V6 b v -> have Ord.total a b
    lemma antisym x y
        proof
            match x
                V4 a   ->
                    match y
                        V4 b   -> have Ord.antisym a b
                        V6 _ _ -> auto
                V6 a u ->
                    match y
                        V4 _   -> auto
                        V6 b v -> have Ord.antisym a b

# By address, then by port.
instance Ord SocketAddr
    transparent fn le x y
        Ord.le x.ip y.ip and (not (Ord.le y.ip x.ip) or x.port <= y.port)
    lemma trans x y z
        proof
            have Ord.trans x.ip y.ip z.ip
            if Ord.le z.ip x.ip
                have Ord.trans y.ip z.ip x.ip
                have Ord.trans z.ip x.ip y.ip
            else
                auto
    lemma total x y
        proof
            have Ord.total x.ip y.ip
    lemma antisym x y
        proof
            have Ord.antisym x.ip y.ip

# ── Writing addresses ────────────────────────────────────────────────────────
# Addresses are written and read as lists of ASCII bytes, which the proofs
# take apart by their constructors.

fn ip_text ip -> t : ip~Ip, t~List U8
    match ip
        V4 b      -> dotted (array.to_list b)
        V6 b zone -> v6_text (array.to_list b) ++ zone_text zone

fn socket_addr_text a -> t : a~SocketAddr, t~List U8
    match a.ip
        V4 _   -> ip_text a.ip ++ (':' :: decimal a.port)
        V6 _ _ -> '[' :: (ip_text a.ip ++ (']' :: ':' :: decimal a.port))

# Four octets in dotted decimal.
fn dotted q -> t : q~List U8, t~List U8
    match q
        [a, b, c, d] -> dec_text a ++ ('.' :: dec_text b ++ ('.' :: dec_text c ++ ('.' :: dec_text d)))
        _            -> []

# The first 12 bytes of an IPv4-mapped IPv6 address.
let MAPPED = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255]

# An IPv6 address's 16 bytes as RFC 5952 writes them.
fn v6_text bs -> t : bs~List U8, t~List U8
    if list.take 12 bs == MAPPED
        [':', ':', 'f', 'f', 'f', 'f', ':'] ++ dotted (list.drop 12 bs)
    else
        match gap bs 0 None
            None        -> groups_text bs
            Some (s, l) -> groups_text (list.take (2 * s) bs) ++ (':' :: ':' :: groups_text (list.drop (2 * (s + l)) bs))

# Groups of two bytes each in hexadecimal, separated by `:`.
fn groups_text bs -> t : bs~List U8, t~List U8
    match bs
        [a, b]         -> hex_text (a * 256 + b)
        a :: b :: rest -> hex_text (a * 256 + b) ++ (':' :: groups_text rest)
        _              -> []

fn zone_text zone -> t : zone~U32, t~List U8
    if zone == 0 then [] else '%' :: decimal zone

# The longest run of two or more zero groups of the 16 bytes `bs`, the
# first of the longest: the group it starts at and how many groups it has.
# Groups from `i` on are looked at; `best` is the best before them.
fn gap bs i best -> r : bs~List U8, i~Nat, i <= 8, best~Option (Nat, Nat), zero_run bs best,
                        r~Option (Nat, Nat), zero_run bs r
    decreasing 8 - i
    if i >= 8
        best
    else
        let k = zero_groups (list.drop (2 * i) bs)
        have zeros_within (list.drop (2 * i) bs) k
        let longer = match best
            None        -> k >= 2
            Some (_, l) -> k > l
        gap bs (i + 1) (if longer and i + k <= 8 then Some (i, k) else best)

# Whether `r`, if it is a run, is two or more zero groups of `bs`.
fn zero_run bs r -> ok : bs~List U8, r~Option (Nat, Nat), ok~Bool
    match r
        None        -> True
        Some (s, l) -> l >= 2 and s + l <= 8 and zeros_first (2 * l) (list.drop (2 * s) bs)

# How many zero groups `bs` starts with.
fn zero_groups bs -> n : bs~List U8, n~Nat, zeros_first (2 * n) bs
    match bs
        0 :: 0 :: rest -> 1 + zero_groups rest
        _              -> 0

# Whether `bs` starts with `k` zero bytes.
fn zeros_first k bs -> r : k~Nat, bs~List U8, r~Bool
    if k == 0
        True
    else
        match bs
            x :: rest -> x == 0 and zeros_first (k - 1) rest
            []        -> False

lemma zeros_within bs k : bs~List U8, k~Nat, zeros_first (2 * k) bs
    ensures 2 * k <= list.length bs
    proof
        if k == 0
            auto
        else
            match bs
                _ :: _ :: rest -> have zeros_within rest (k - 1)
                _              -> auto

# `k` zero bytes.
fn zeros k -> r : k~Nat, r~List U8, list.length r == k
    if k == 0 then [] else 0 :: zeros (k - 1)

# A hexadecimal digit's character, lowercase.
fn hex_digit d -> c : d~Nat, d < 16, c~U8
    if d < 10 then '0' + d else 'a' + (d - 10)

# A group in hexadecimal, lowercase, without leading zeros.
fn hex_text n -> t : n~Nat, n < 65536, t~List U8
    if n < 16
        [hex_digit n]
    else if n < 256
        [hex_digit (n / 16), hex_digit (n % 16)]
    else if n < 4096
        [hex_digit (n / 256), hex_digit (n / 16 % 16), hex_digit (n % 16)]
    else
        [hex_digit (n / 4096), hex_digit (n / 256 % 16), hex_digit (n / 16 % 16), hex_digit (n % 16)]

# An octet in decimal, without leading zeros.
fn dec_text n -> t : n~Nat, n < 256, t~List U8
    if n < 10
        ['0' + n]
    else if n < 100
        ['0' + n / 10, '0' + n % 10]
    else
        ['0' + n / 100, '0' + n / 10 % 10, '0' + n % 10]

# A number in decimal, without leading zeros.
fn decimal n -> t : n~Nat, t~List U8
    decreasing n
    if n < 10 then ['0' + n] else decimal (n / 10) ++ ['0' + n % 10]

# ── Reading addresses ────────────────────────────────────────────────────────

fn ip_of xs -> r : xs~List U8, r~Option Ip
    match element xs
        Some (q, []) if list.length q == 4 -> Some (V4 (array.from_list q))
        _                                  ->
            match v6_of xs
                Some (bs, zone) -> if list.length bs == 16 then Some (V6 (array.from_list bs) zone) else None
                None            -> None

fn socket_addr_of xs -> r : xs~List U8, r~Option SocketAddr
    match xs
        '[' :: rest ->
            let (inside, after) = before ']' rest
            match after
                ']' :: ':' :: p ->
                    match v6_of inside
                        Some (bs, zone) ->
                            match port_of p
                                Some n -> if list.length bs == 16 then Some (SocketAddr (V6 (array.from_list bs) zone) n) else None
                                None   -> None
                        None            -> None
                _               -> None
        _           ->
            match quad xs
                Some (q, ':' :: p) ->
                    match port_of p
                        Some n -> Some (SocketAddr (V4 (array.from_list q)) n)
                        None   -> None
                _                  -> None

# The bytes of `xs` before the first `c`, and the rest from it.
fn before c xs -> r : c~U8, xs~List U8, r~(List U8, List U8)
    match xs
        x :: rest ->
            if x == c
                ([], xs)
            else
                let (ys, after) = before c rest
                (x :: ys, after)
        []        -> ([], [])

fn port_of ds -> r : ds~List U8, r~Option U16
    let n = number ds
    match n
        Some p -> if p < 65536 then Some p else None
        None   -> None

# The number that the decimal digits `ds`, and nothing else, write.
fn number ds -> r : ds~List U8, r~Option Nat
    let (digits, rest) = run False ds
    if digits != [] and rest == [] then Some (dec_from 0 digits) else None

fn is_digit c -> r : c~Nat, r~Bool
    '0' <= c and c <= '9'

fn is_hex c -> r : c~Nat, r~Bool
    is_digit c or ('a' <= c and c <= 'f') or ('A' <= c and c <= 'F')

# Whether `c` is a hexadecimal digit (`hex`) or a decimal one.
fn accepts hex c -> r : hex~Bool, c~Nat, r~Bool
    if hex then is_hex c else is_digit c

# What a digit is worth; 0 for any other byte.
fn digit_value c -> d : c~Nat, d~Nat, d < 16
    if is_digit c
        c - '0'
    else if 'a' <= c and c <= 'f'
        c - 'a' + 10
    else if 'A' <= c and c <= 'F'
        c - 'A' + 10
    else
        0

# The number the hexadecimal digits `ds` write, after digits making `acc`.
fn hex_from acc ds -> n : acc~Nat, ds~List U8, n~Nat
    match ds
        []        -> acc
        d :: rest -> hex_from (acc * 16 + digit_value d) rest

# The number the decimal digits `ds` write, after digits making `acc`.
fn dec_from acc ds -> n : acc~Nat, ds~List U8, n~Nat
    match ds
        []        -> acc
        d :: rest -> dec_from (acc * 10 + digit_value d) rest

# The longest prefix of `xs` of hexadecimal (`hex`) or decimal digits, and
# the rest.
fn run hex xs -> r : hex~Bool, xs~List U8, r~(List U8, List U8),
                     match r
                         (ys, rest) -> list.length ys + list.length rest == list.length xs
    match xs
        x :: rest ->
            if accepts hex x
                let (ys, after) = run hex rest
                (x :: ys, after)
            else
                ([], xs)
        []        -> ([], [])

# An octet in decimal at the front of `xs`, without leading zeros, and
# what follows it.
fn octet xs -> r : xs~List U8, r~Option (U8, List U8),
                   match r
                       Some (_, rest) -> list.length rest < list.length xs
                       None           -> True
    let (ds, rest) = run False xs
    let n = dec_from 0 ds
    match ds
        []        -> None
        d :: more -> if n < 256 and (d != '0' or more == []) then Some (n, rest) else None

# An IPv4 address in dotted decimal at the front of `xs`, and what follows.
fn quad xs -> r : xs~List U8, r~Option (List U8, List U8),
                  match r
                      Some (q, rest) -> list.length q == 4 and list.length rest < list.length xs
                      None           -> True
    match octet xs
        Some (a, '.' :: r1) ->
            match octet r1
                Some (b, '.' :: r2) ->
                    match octet r2
                        Some (c, '.' :: r3) ->
                            match octet r3
                                Some (d, r4) -> Some ([a, b, c, d], r4)
                                None         -> None
                        _                   -> None
                _                   -> None
        _                   -> None

# The group, or the IPv4 address in dotted decimal, at the front of `xs`:
# its bytes (two for a group, four for an IPv4 address) and what follows.
fn element xs -> r : xs~List U8, r~Option (List U8, List U8),
                     match r
                         Some (bs, rest) -> (list.length bs == 2 or list.length bs == 4) and list.length rest < list.length xs
                         None            -> True
    let (ds, rest) = run True xs
    match rest
        '.' :: _ -> quad xs
        _        ->
            let n = hex_from 0 ds
            if list.length ds >= 1 and list.length ds <= 4 and n < 65536 then Some ([n / 256, n % 256], rest) else None

# What `pieces` reads: the bytes of the groups up to the end, with the
# zone's digits if a `%` comes next; or up to a `::`, with what follows it.
enum Pieces
    End bs zone : bs~List U8, zone~Option (List U8)
    Gap bs rest : bs~List U8, rest~List U8

# Groups separated by `:`, an IPv4 address in dotted decimal only last.
fn pieces xs -> r : xs~List U8, r~Option Pieces
    decreasing list.length xs
    match element xs
        None            -> None
        Some (bs, rest) ->
            match rest
                []                  -> Some (End bs None)
                '%' :: z            -> Some (End bs (Some z))
                ':' :: ':' :: after -> if list.length bs == 2 then Some (Gap bs after) else None
                ':' :: after        ->
                    if list.length bs == 2
                        match pieces after
                            Some (End cs z)      -> Some (End (bs ++ cs) z)
                            Some (Gap cs after2) -> Some (Gap (bs ++ cs) after2)
                            None                 -> None
                    else
                        None
                _                   -> None

# An IPv6 address's bytes and zone.
fn v6_of xs -> r : xs~List U8, r~Option (List U8, U32)
    match xs
        ':' :: ':' :: rest -> after_gap [] rest
        _                  ->
            match pieces xs
                Some (End h z)    -> if list.length h == 16 then with_zone h z else None
                Some (Gap h rest) -> after_gap h rest
                None              -> None

# After `h` and `::`, the rest of an IPv6 address.
fn after_gap h rest -> r : h~List U8, rest~List U8, r~Option (List U8, U32)
    match rest
        []       -> filled h [] None
        '%' :: z -> filled h [] (Some z)
        _        ->
            match pieces rest
                Some (End t z) -> filled h t z
                _              -> None

# The bytes `h`, zeros for the `::` between, and the bytes `t`.
fn filled h t z -> r : h~List U8, t~List U8, z~Option (List U8), r~Option (List U8, U32)
    let n = list.length h + list.length t
    if n <= 14 then with_zone (h ++ (zeros (16 - n) ++ t)) z else None

fn with_zone bs z -> r : bs~List U8, z~Option (List U8), r~Option (List U8, U32)
    match z
        None    -> Some (bs, 0)
        Some ds ->
            match number ds
                Some n -> if n < 4294967296 then Some (bs, n) else None
                None   -> None

# ── Connections ──────────────────────────────────────────────────────────────

# A socket that listens for connections: a resource.
export abstract enum Listener
# A TCP connection: a resource.
export abstract enum Conn

# How to listen.
export record ListenOpts
    backlog~Nat        # connections the system may hold that `accept` hasn't taken yet; the system may lower it
    reuse_port~Bool    # several listeners on one address, in this program or others; the system spreads connections among them
    v6_only~Bool       # an IPv6 listener refuses IPv4 peers

# A backlog of 1024, the address not shared, IPv4 peers allowed.
export let LISTEN_DEFAULTS = ListenOpts 1024 False False

# Listen on `addr`. A port whose earlier connections are still closing can
# be listened on again at once.
export fn listen addr opts net -> r : addr~SocketAddr, opts~ListenOpts, net~Net,
                                      r~Io (Result NetError Listener)
    do
        got <- os_listen (raw addr) opts.backlog opts.reuse_port opts.v6_only net
        pure (failing got)

# A connection `accept` took, and its peer's address.
export record Accepted
    conn~Conn
    peer~SocketAddr

# The next connection. It waits until one arrives or a `Stopper` stops it.
# `Err Exhausted` and `Err Aborted` leave the listener usable: back off or
# retry.
export fn accept l -> r : l~Listener, r~Io (Result NetError Accepted, Listener)
    do
        (got, l) <- os_accept l
        match got
            Ok (c, p) -> pure (Ok (Accepted c (socket_addr p)), l)
            Err f     -> pure (Err (error f), l)

# The address the listener listens on: with the port the system chose for
# port 0.
export fn local l -> r : l~Listener, r~Io (SocketAddr, Listener)
    do
        (a, l) <- os_local l
        pure (socket_addr a, l)

# Stop listening.
export fn close_listener l -> r : l~Listener, r~Io (Result NetError Unit)
    do
        got <- os_close_listener l
        pure (failing got)

# Connect to `addr`. It waits for the connection to be made, up to `until`
# (there is no socket yet to hold a deadline).
export fn connect addr until net -> r : addr~SocketAddr, until~Option Instant, net~Net,
                                        r~Io (Result NetError Conn)
    do
        got <- os_connect (raw addr) (nanos_of until) net
        pure (failing got)

# At most `max` bytes, waiting until at least one is there. Empty only when
# the peer has finished sending (it shut down its sending side, or closed),
# as `files.read_some` is empty only at the end of a file.
export fn read_some max c -> r : max~Nat, max > 0, c~Conn,
                                 r~Io (Result NetError (b~Bytes, len b <= max), Conn)
    do
        (got, c) <- os_read max c
        pure (failing got, c)

# Write all of `b`. It waits while the peer isn't taking data, which is the
# backpressure. If it fails, an unknown prefix of `b` may have been sent.
export fn write b c -> r : b~Bytes, c~Conn, r~Io (Result NetError Unit, Conn)
    do
        (got, c) <- os_write b c
        pure (failing got, c)

# Stop sending: the peer reads the end of the stream, and this side can
# still read.
export fn shutdown_write c -> r : c~Conn, r~Io (Result NetError Unit, Conn)
    do
        (got, c) <- os_shutdown_write c
        pure (failing got, c)

# Close the connection.
export fn close c -> r : c~Conn, r~Io (Result NetError Unit)
    do
        got <- os_close c
        pure (failing got)

# The peer's address.
export fn peer c -> r : c~Conn, r~Io (SocketAddr, Conn)
    do
        (a, c) <- os_peer c
        pure (socket_addr a, c)

# The connection's own address.
export fn local_of c -> r : c~Conn, r~Io (SocketAddr, Conn)
    do
        (a, c) <- os_local_of c
        pure (socket_addr a, c)

# ── Deadlines ────────────────────────────────────────────────────────────────

# When a connection's reads and writes stop waiting. A read or write that
# waits past its deadline gives `Err TimedOut` and hands the connection
# back, still usable.
export record Deadlines
    read~Option Instant
    write~Option Instant

# No deadlines: what a new connection, accepted or connected, has.
export let NO_DEADLINES = Deadlines None None

# The connection with deadlines `d`, in place of those it had. Only the
# connection the program holds changes, so this is no action.
export fn with_deadlines d c -> r : d~Deadlines, c~Conn, r~Conn
    os_deadlines (nanos_of d.read) (nanos_of d.write) c

# ── Stopping from another behaviour ──────────────────────────────────────────

# A way to stop a socket's waits from anywhere: an ordinary value, copied,
# kept in cowns, sent anywhere.
export abstract enum Stopper

# A `Stopper` for the listener, and the listener back.
export fn stopper l -> r : l~Listener, r~Io (Listener, Stopper)
    __builtin

# A `Stopper` for the connection, and the connection back.
export fn conn_stopper c -> r : c~Conn, r~Io (Conn, Stopper)
    __builtin

# The operation waiting now, and every later one, gives `Err Stopped`. The
# owner still closes the socket. It does nothing once the socket is closed.
export fn stop s -> r : s~Stopper, r~Io Unit
    __builtin

# ── Options ──────────────────────────────────────────────────────────────────

# A connection's options.
export record ConnOpts
    nodelay~Bool                       # small writes go out at once, not held to be combined (Nagle's algorithm off)
    keepalive~Option Duration          # probe an idle peer after this long, to find one that is gone
    send_buffer~Option Nat             # the system's buffer for data not yet sent; None: the system's default
    recv_buffer~Option Nat             # the system's buffer for data not yet read

# What accepted and connected sockets start with, as in Go: no delay, and
# keepalive probes after 15 seconds.
export let CONN_DEFAULTS = ConnOpts True (Some (time.secs 15)) None None

# Set the connection's options.
export fn configure o c -> r : o~ConnOpts, c~Conn, r~Io (Result NetError Unit, Conn)
    let keepalive = match o.keepalive
        Some d -> Some d.ns
        None   -> None
    do
        (got, c) <- os_configure o.nodelay keepalive o.send_buffer o.recv_buffer c
        pure (failing got, c)

# ── Names ────────────────────────────────────────────────────────────────────

# The addresses of `host`, from the system's resolver (as configured: its
# hosts file, DNS).
export fn resolve host port net -> r : host~Bytes, port~U16, net~Net,
                                       r~Io (Result NetError (List SocketAddr))
    do
        got <- os_resolve host port net
        match got
            Ok found -> pure (Ok (list.map socket_addr found))
            Err f    -> pure (Err (error f))

# Resolve `host`, then try its addresses in RFC 8305's order (IPv6 and IPv4
# interleaved, starting with the resolver's first), one at a time, until one
# connects, all before `until`. If none does, the first one's error.
export fn dial host port until net -> r : host~Bytes, port~U16, until~Option Instant, net~Net,
                                          r~Io (Result NetError Conn)
    do
        found <- resolve host port net
        match found
            Ok addrs -> attempt (interleave addrs) until net None
            Err e    -> pure (Err e)

# Connect to the first of `addrs` that takes the connection; `first` is the
# first error so far.
fn attempt addrs until net first -> r : addrs~List SocketAddr, until~Option Instant, net~Net,
                                        first~Option NetError, r~Io (Result NetError Conn)
    match addrs
        []        ->
            let e = match first
                Some e -> e
                None   -> NoSuchHost
            pure (Err e)
        a :: rest ->
            do
                got <- connect a until net
                match got
                    Ok c  -> pure (Ok c)
                    Err e ->
                        let kept = match first
                            Some f -> f
                            None   -> e
                        attempt rest until net (Some kept)

# The addresses in RFC 8305's order: alternately of the first address's
# family and of the other, each family in the order given.
fn interleave addrs -> r : addrs~List SocketAddr, r~List SocketAddr
    match addrs
        []     -> []
        a :: _ ->
            let v6 = is_v6 a
            alternate (family v6 addrs) (family (not v6) addrs)

# The addresses of `addrs` that are IPv6 ones (`v6`) or IPv4 ones, in order.
fn family v6 addrs -> r : v6~Bool, addrs~List SocketAddr, r~List SocketAddr
    match addrs
        []        -> []
        a :: rest -> if is_v6 a == v6 then a :: family v6 rest else family v6 rest

fn is_v6 a -> r : a~SocketAddr, r~Bool
    match a.ip
        V4 _   -> False
        V6 _ _ -> True

# The first of `xs`, the first of `ys`, the second of `xs`, and so on.
fn alternate xs ys -> r : xs~List SocketAddr, ys~List SocketAddr, r~List SocketAddr
    decreasing list.length xs + list.length ys
    match xs
        []      -> ys
        x :: xr -> x :: alternate ys xr

# ── Errors ───────────────────────────────────────────────────────────────────

# Why a network operation failed.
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

# The error in words.
export fn describe e -> s : e~NetError, s~String
    match e
        TimedOut             -> "the deadline passed"
        Stopped              -> "stopped"
        Denied               -> "permission denied"
        Refused              -> "connection refused"
        Reset                -> "connection reset by the peer"
        Aborted              -> "the connection was aborted before it was accepted"
        Unreachable          -> "the network or host is unreachable"
        AddrInUse            -> "the address is already in use"
        AddrUnavailable      -> "the address isn't this machine's"
        Exhausted            -> "out of descriptors or memory"
        NoSuchHost           -> "no address found for the name"
        ResolveFailed reason -> "resolving the name failed: " ++ reason
        Other code           -> os_message code

# ── The runtime's side ───────────────────────────────────────────────────────
# The builtins take and give plain data: an address as its bytes, zone and
# port (`Raw`); an error as its kind (`NetError`'s constructors in order),
# the system's error number and the resolver's reason (`Fail`).

type Raw = r~((x~Bytes, len x == 4 or len x == 16), U32, U16)
type Fail = f~(Nat, Nat, String)

fn raw a -> r : a~SocketAddr, r~Raw
    match a.ip
        V4 b      -> (b, 0, a.port)
        V6 b zone -> (b, zone, a.port)

fn socket_addr r -> a : r~Raw, a~SocketAddr
    let (b, zone, port) = r
    if len b == 4 then SocketAddr (V4 b) port else SocketAddr (V6 b zone) port

fn error f -> e : f~Fail, e~NetError
    let (kind, code, reason) = f
    match kind
        0  -> TimedOut
        1  -> Stopped
        2  -> Denied
        3  -> Refused
        4  -> Reset
        5  -> Aborted
        6  -> Unreachable
        7  -> AddrInUse
        8  -> AddrUnavailable
        9  -> Exhausted
        10 -> NoSuchHost
        11 -> ResolveFailed reason
        _  -> Other code

fn failing r -> s : r~own (Result Fail a), s~Result NetError a
    match r
        Ok x  -> Ok x
        Err f -> Err (error f)

fn nanos_of t -> n : t~Option Instant, n~Option Nat
    match t
        Some i -> Some (time.nanos i)
        None   -> None

fn os_listen a backlog reuse_port v6_only net -> r : a~Raw, backlog~Nat, reuse_port~Bool, v6_only~Bool, net~Net,
                                                     r~Io (Result Fail Listener)
    __builtin

fn os_accept l -> r : l~Listener, r~Io (Result Fail (Conn, Raw), Listener)
    __builtin

fn os_local l -> r : l~Listener, r~Io (Raw, Listener)
    __builtin

fn os_close_listener l -> r : l~Listener, r~Io (Result Fail Unit)
    __builtin

fn os_connect a until net -> r : a~Raw, until~Option Nat, net~Net, r~Io (Result Fail Conn)
    __builtin

fn os_read max c -> r : max~Nat, max > 0, c~Conn, r~Io (Result Fail (b~Bytes, len b <= max), Conn)
    __builtin

fn os_write b c -> r : b~Bytes, c~Conn, r~Io (Result Fail Unit, Conn)
    __builtin

fn os_shutdown_write c -> r : c~Conn, r~Io (Result Fail Unit, Conn)
    __builtin

fn os_close c -> r : c~Conn, r~Io (Result Fail Unit)
    __builtin

fn os_peer c -> r : c~Conn, r~Io (Raw, Conn)
    __builtin

fn os_local_of c -> r : c~Conn, r~Io (Raw, Conn)
    __builtin

fn os_deadlines read write c -> r : read~Option Nat, write~Option Nat, c~Conn, r~Conn
    __builtin

fn os_configure nodelay keepalive send recv c -> r : nodelay~Bool, keepalive~Option Nat, send~Option Nat,
                                                     recv~Option Nat, c~Conn, r~Io (Result Fail Unit, Conn)
    __builtin

fn os_resolve host port net -> r : host~Bytes, port~U16, net~Net, r~Io (Result Fail (List Raw))
    __builtin

# The system's words for its error number `code`.
fn os_message code -> s : code~Nat, s~String
    __builtin
