# net.ck — TCP connections (SPEC §8.4). `Net` is the authority to use the
# network (copied on use); a `Listener` and a `Conn` are resources, threaded
# through the calls that use them as `(result, socket)` and closed
# explicitly. A wait holds no thread: its behaviour parks until the socket is
# ready, its deadline passes, or a `Stopper` stops it (§13.8). Every failure
# is a `NetError`, and the socket comes back, still usable.
module std.net

import std.core (Bool, Bytes, List, Nat, Option, Ord, Result, String, U16, U32, U8, Unit, len, not)
import std.monad (pure)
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
    V4 (from_octets octets)

# The IPv6 address of eight 16-bit groups, with zone 0:
# `v6 [0, 0, 0, 0, 0, 0, 0, 1]`.
export fn v6 groups -> r : groups~(g~List U16, list.length g == 8), r~Ip
    V6 (from_octets (group_bytes groups)) 0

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
    ip_of (listed s 0)

# The address and port that `s` writes: `10.0.0.1:80`, or `[::1]:443` with
# the IPv6 address in brackets.
export fn parse_socket_addr s -> r : s~Bytes, r~Option SocketAddr
    socket_addr_of (listed s 0)

# RFC 5952's form: IPv4 in dotted decimal; IPv6 in lowercase hexadecimal
# without leading zeros, the longest run of two or more zero groups (the
# first of the longest) written `::`, an IPv4-mapped address with its IPv4
# address in dotted decimal (`::ffff:10.0.0.1`), and a zone other than 0
# after `%`.
instance Display Ip
    fn display ip os
        from_chars (ip_onto ip [])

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

# An address's bytes as a list, taken as `Bytes`: at the fields' types,
# `Bytes` of one length, `Seq` would cut pieces of other lengths.
fn octets b -> r : b~Bytes, r~List U8, list.length r == len b
    list.from b

# Octets as `Bytes`, as many as there are in the list. (Taken as a
# `List U8`: at a refinement of it, a list of one length, `Seq` would cut
# pieces of other lengths.)
fn from_octets l -> r : l~List U8, r~Bytes, len r == list.length l
    have array.len_from l
    array.from l

# An address's bytes as a list, made into an array, are its bytes.
lemma octets_back b : b~Bytes
    ensures from_octets (octets b) == b
    proof
        have array.from_list_from b

# The address's text, before `rest`.
fn ip_onto ip rest -> t : ip~Ip, rest~List U8, t~List U8
    match ip
        V4 b      -> dotted_onto (octets b) rest
        V6 b zone -> v6_onto (octets b) (zone_onto zone rest)

fn socket_addr_text a -> t : a~SocketAddr, t~List U8
    match a.ip
        V4 _   -> ip_onto a.ip (':' :: decimal_onto a.port [])
        V6 _ _ -> '[' :: ip_onto a.ip (']' :: ':' :: decimal_onto a.port [])

# Four octets in dotted decimal, before `rest`.
fn dotted_onto q rest -> t : q~List U8, rest~List U8, t~List U8
    match q
        [a, b, c, d] -> dec_onto a ('.' :: dec_onto b ('.' :: dec_onto c ('.' :: dec_onto d rest)))
        _            -> rest

# The first 12 bytes of an IPv4-mapped IPv6 address.
let MAPPED = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255]

# An IPv6 address's 16 bytes as RFC 5952 writes them, before `rest`.
fn v6_onto bs rest -> t : bs~List U8, rest~List U8, t~List U8
    if list.take 12 bs == MAPPED
        ':' :: ':' :: 'f' :: 'f' :: 'f' :: 'f' :: ':' :: dotted_onto (list.drop 12 bs) rest
    else
        match gap bs 0 None
            None        -> groups_onto bs rest
            Some (s, l) -> gapped_onto bs s l rest

# The groups of `bs` before group `s` and from group `s + l` on, with `::`
# between them, before `rest`.
fn gapped_onto bs s l rest -> t : bs~List U8, s~Nat, l~Nat, rest~List U8, t~List U8
    groups_onto (list.take (2 * s) bs) (':' :: ':' :: groups_onto (list.drop (2 * (s + l)) bs) rest)

# Groups of two bytes each in hexadecimal, separated by `:`, before `rest`.
fn groups_onto bs rest -> t : bs~List U8, rest~List U8, t~List U8
    match bs
        [a, b]         -> hex_onto (a * 256 + b) rest
        a :: b :: more -> hex_onto (a * 256 + b) (':' :: groups_onto more rest)
        _              -> rest

# A zone other than 0 after `%`, before `rest`.
fn zone_onto zone rest -> t : zone~U32, rest~List U8, t~List U8
    if zone == 0 then rest else '%' :: decimal_onto zone rest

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

# `k` zero bytes.
fn zeros k -> r : k~Nat, r~List U8, list.length r == k
    if k == 0 then [] else 0 :: zeros (k - 1)

# A hexadecimal digit's character, lowercase.
fn hex_digit d -> c : d~Nat, d < 16, c~U8
    if d < 10 then '0' + d else 'a' + (d - 10)

# A group in hexadecimal, lowercase, without leading zeros, before `rest`.
fn hex_onto n rest -> t : n~Nat, n < 65536, rest~List U8, t~List U8
    if n < 16
        hex_digit n :: rest
    else if n < 256
        hex_digit (n / 16) :: hex_digit (n % 16) :: rest
    else if n < 4096
        hex_digit (n / 256) :: hex_digit (n / 16 % 16) :: hex_digit (n % 16) :: rest
    else
        hex_digit (n / 4096) :: hex_digit (n / 256 % 16) :: hex_digit (n / 16 % 16) :: hex_digit (n % 16) :: rest

# An octet in decimal, without leading zeros, before `rest`.
fn dec_onto n rest -> t : n~Nat, n < 256, rest~List U8, t~List U8
    if n < 10
        '0' + n :: rest
    else if n < 100
        '0' + n / 10 :: '0' + n % 10 :: rest
    else
        '0' + n / 100 :: '0' + n / 10 % 10 :: '0' + n % 10 :: rest

# A number in decimal, without leading zeros, before `rest`.
fn decimal_onto n rest -> t : n~Nat, rest~List U8, t~List U8
    decreasing n
    if n < 10 then '0' + n :: rest else decimal_onto (n / 10) ('0' + n % 10 :: rest)

# ── Reading addresses ────────────────────────────────────────────────────────

# The bytes of `s` from `i` on.
fn listed s i -> r : s~Bytes, i~Nat, i <= len s, r~List U8
    decreasing len s - i
    if i < len s then s[i] :: listed s (i + 1) else []

fn ip_of xs -> r : xs~List U8, r~Option Ip
    match element xs
        Some (q, []) if list.length q == 4 -> Some (V4 (from_octets q))
        _ ->
            match v6_of xs
                Some (bs, zone) -> if list.length bs == 16 then Some (V6 (from_octets bs) zone) else None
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
                                Some n -> if list.length bs == 16 then Some (SocketAddr (V6 (from_octets bs) zone) n) else None
                                None   -> None
                        None            -> None
                _               -> None
        _           ->
            match quad xs
                Some (q, ':' :: p) ->
                    match port_of p
                        Some n -> Some (SocketAddr (V4 (from_octets q)) n)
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

# ── Reading back what is written ─────────────────────────────────────────────

# `parse_ip` reads back what `display` writes.
export lemma parse_ip_display ip : ip~Ip
    ensures parse_ip (display ip []).bytes == Some ip
    proof
        let t = ip_onto ip []
        have ip_ascii ip
        have listed_chars t
        have display ip [] == from_chars t
        have parse_ip (display ip []).bytes == ip_of t
        match ip
            V4 b      ->
                let q = octets b
                have t == dotted_onto q []
                have element_dotted q []
                have ip_of t == Some (V4 (from_octets q))
                have octets_back b
            V6 b zone ->
                have v6_back (octets b) zone
                have octets_back b

# The text of an address is ASCII.
lemma ip_ascii ip : ip~Ip
    ensures ascii (ip_onto ip [])
    proof
        match ip
            V4 b      -> have dotted_ascii (octets b) []
            V6 b zone ->
                have zone_ascii zone []
                have v6_ascii (octets b) (zone_onto zone [])

lemma hex_ascii g rest : g~Nat, g < 65536, rest~List U8, ascii rest
    ensures ascii (hex_onto g rest)
    proof
        auto

lemma dec_ascii n rest : n~Nat, n < 256, rest~List U8, ascii rest
    ensures ascii (dec_onto n rest)
    proof
        auto

lemma dotted_ascii q rest : q~List U8, rest~List U8, ascii rest
    ensures ascii (dotted_onto q rest)
    proof
        match q
            [a, b, c, d] ->
                have dec_ascii d rest
                have dec_ascii c ('.' :: dec_onto d rest)
                have dec_ascii b ('.' :: dec_onto c ('.' :: dec_onto d rest))
                have dec_ascii a ('.' :: dec_onto b ('.' :: dec_onto c ('.' :: dec_onto d rest)))
            _            -> auto

lemma decimal_ascii n rest : n~Nat, rest~List U8, ascii rest
    ensures ascii (decimal_onto n rest)
    proof
        if n < 10
            auto
        else
            have decimal_ascii (n / 10) ('0' + n % 10 :: rest)

lemma zone_ascii zone rest : zone~U32, rest~List U8, ascii rest
    ensures ascii (zone_onto zone rest)
    proof
        have decimal_ascii zone rest

lemma groups_ascii bs rest : bs~List U8, rest~List U8, ascii rest
    ensures ascii (groups_onto bs rest)
    proof
        match bs
            [a, b]         -> have hex_ascii (a * 256 + b) rest
            a :: b :: more ->
                have groups_ascii more rest
                have hex_ascii (a * 256 + b) (':' :: groups_onto more rest)
            _              -> auto

lemma v6_ascii bs rest : bs~List U8, rest~List U8, ascii rest
    ensures ascii (v6_onto bs rest)
    proof
        if list.take 12 bs == MAPPED
            have dotted_ascii (list.drop 12 bs) rest
        else
            match gap bs 0 None
                None        -> have groups_ascii bs rest
                Some (s, l) ->
                    let t = groups_onto (list.drop (2 * (s + l)) bs) rest
                    have groups_ascii (list.drop (2 * (s + l)) bs) rest
                    have groups_ascii (list.take (2 * s) bs) (':' :: ':' :: t)
                    have v6_onto bs rest == gapped_onto bs s l rest
                    have gapped_onto bs s l rest == groups_onto (list.take (2 * s) bs) (':' :: ':' :: t)

# Whether every byte of `t` is ASCII.
fn ascii t -> r : t~List U8, r~Bool
    match t
        []        -> True
        c :: rest -> c < 128 and ascii rest

# Bytes after others are read as they are on their own.
lemma listed_shift x y j : x~Bytes, y~Bytes, j~Nat, j <= len y
    ensures listed (x ++ y) (len x + j) == listed y j
    proof
        decreasing len y - j
        if j < len y
            have len (x ++ y) == len x + len y
            have (x ++ y)[len x + j] == y[j]
            have listed_shift x y (j + 1)
        else
            auto

# The bytes of ASCII characters are the characters.
lemma listed_chars t : t~List U8, ascii t
    ensures listed (from_chars t).bytes 0 == t
    proof
        match t
            []        ->
                have string.from_chars_nil
            c :: rest ->
                have string.from_chars_cons c rest
                have string.from_char_bytes c
                have listed_shift (string.from_char c).bytes (from_chars rest).bytes 0
                have listed_chars rest

# Whether `rest` doesn't start with a digit (a hexadecimal one if `hex`).
fn stops hex rest -> r : hex~Bool, rest~List U8, r~Bool
    match rest
        []     -> True
        x :: _ -> not (accepts hex x)

# A run of digits ends where they do.
lemma run_stops hex rest : hex~Bool, rest~List U8, stops hex rest
    ensures run hex rest == ([], rest)
    proof
        match rest
            []     -> auto
            _ :: _ -> auto

# `octet` reads back an octet `dec_onto` writes.
lemma octet_onto n rest : n~Nat, n < 256, rest~List U8, stops False rest
    ensures octet (dec_onto n rest) == Some (n, rest)
    proof
        have run_stops False rest

# A run of hexadecimal digits takes an octet's decimal digits.
lemma run_dec n rest : n~Nat, n < 256, rest~List U8, stops True rest
    ensures match run True (dec_onto n rest)
        (_, after) -> after == rest
    proof
        have run_stops True rest
        if n < 10
            auto
        else if n < 100
            have n / 10 < 10
        else
            have n / 100 < 10 and n / 10 % 10 < 10

# `quad` reads back the four octets `dotted_onto` writes.
lemma quad_onto q rest : q~List U8, list.length q == 4, rest~List U8, stops False rest
    ensures quad (dotted_onto q rest) == Some (q, rest)
    proof
        match q
            [a, b, c, d] ->
                have octet_onto d rest
                have octet_onto c ('.' :: dec_onto d rest)
                have octet_onto b ('.' :: dec_onto c ('.' :: dec_onto d rest))
                have octet_onto a ('.' :: dec_onto b ('.' :: dec_onto c ('.' :: dec_onto d rest)))
            _            -> auto

# Whether `rest` may follow a group: nothing, `:` or `%`.
fn after_group rest -> r : rest~List U8, r~Bool
    match rest
        []     -> True
        x :: _ -> x == ':' or x == '%'

# A digit `hex_digit` writes is one, worth what it was written for.
lemma hex_digit_value d : d~Nat, d < 16
    ensures is_hex (hex_digit d) and digit_value (hex_digit d) == d and hex_digit d != ':'
    proof
        auto

# A run of hexadecimal digits reads a group `hex_onto` writes.
lemma run_hex g rest : g~Nat, g < 65536, rest~List U8, stops True rest
    ensures run True (hex_onto g rest) == (hex_onto g [], rest)
        and hex_from 0 (hex_onto g []) == g
        and list.length (hex_onto g []) >= 1 and list.length (hex_onto g []) <= 4
    proof
        have run_stops True rest
        have hex_digit_value (g % 16)
        if g < 16
            have hex_digit_value g
        else if g < 256
            have hex_digit_value (g / 16)
        else if g < 4096
            have hex_digit_value (g / 16 % 16)
            have hex_digit_value (g / 256)
        else
            have hex_digit_value (g / 16 % 16)
            have hex_digit_value (g / 256 % 16)
            have hex_digit_value (g / 4096)
            let h0 = hex_digit (g % 16)
            let h1 = hex_digit (g / 16 % 16)
            let h2 = hex_digit (g / 256 % 16)
            let h3 = hex_digit (g / 4096)
            have run True (h0 :: rest) == ([h0], rest)
            have run True (h1 :: h0 :: rest) == ([h1, h0], rest)
            have run True (h2 :: h1 :: h0 :: rest) == ([h2, h1, h0], rest)
            have run True (h3 :: h2 :: h1 :: h0 :: rest) == ([h3, h2, h1, h0], rest)
            have g / 256 == g / 4096 * 16 + g / 256 % 16
            have g / 16 == g / 256 * 16 + g / 16 % 16
            have g == g / 16 * 16 + g % 16
            have hex_from 0 [h3, h2, h1, h0] == ((g / 4096 * 16 + g / 256 % 16) * 16 + g / 16 % 16) * 16 + g % 16

# `element` reads back a group `hex_onto` writes.
lemma element_hex g rest : g~Nat, g < 65536, rest~List U8, after_group rest
    ensures element (hex_onto g rest) == Some ([g / 256, g % 256], rest)
    proof
        have run_hex g rest

# `element` reads back an IPv4 address `dotted_onto` writes.
lemma element_dotted q rest : q~List U8, list.length q == 4, rest~List U8, after_group rest
    ensures element (dotted_onto q rest) == Some (q, rest)
    proof
        have quad_onto q rest
        match q
            [a, b, c, d] ->
                have run_dec a ('.' :: dec_onto b ('.' :: dec_onto c ('.' :: dec_onto d rest)))
            _            -> auto

# Whether `rest` may end an address: nothing, or a zone after `%`.
fn ends rest -> r : rest~List U8, r~Bool
    match rest
        []     -> True
        x :: _ -> x == '%'

# The zone's digits that `pieces` finds in `rest`.
fn zone_of rest -> r : rest~List U8, r~Option (List U8)
    match rest
        '%' :: z -> Some z
        _        -> None

# A group's text starts with a digit, not `:` or `%`.
lemma hex_head g rest : g~Nat, g < 65536, rest~List U8
    ensures match hex_onto g rest
        x :: _ -> x != ':' and x != '%'
        []     -> False
    proof
        if g < 16
            have hex_digit_value g
        else if g < 256
            have hex_digit_value (g / 16)
        else if g < 4096
            have hex_digit_value (g / 256)
        else
            have hex_digit_value (g / 4096)

# So does the text of groups.
lemma groups_head bs rest : bs~List U8, list.length bs >= 2, rest~List U8
    ensures match groups_onto bs rest
        x :: _ -> x != ':' and x != '%'
        []     -> False
    proof
        match bs
            a :: b :: more ->
                have hex_head (a * 256 + b) rest
                have hex_head (a * 256 + b) (':' :: groups_onto more rest)
            _              -> auto

# `pieces` reads a group and a `:` before more groups.
lemma pieces_group xs bs rest : xs~List U8, bs~List U8, rest~List U8, element xs == Some (bs, ':' :: rest), list.length bs == 2,
                                rest != [], list.head rest != Some ':'
    ensures pieces xs == match pieces rest
        Some (End cs z)      -> Some (End (bs ++ cs) z)
        Some (Gap cs after2) -> Some (Gap (bs ++ cs) after2)
        None                 -> None
    proof
        match rest
            x :: more -> auto
            []        -> auto

# `pieces` reads back the groups `groups_onto` writes at the end of an address.
lemma pieces_end bs rest : bs~List U8, list.length bs >= 2, list.length bs % 2 == 0, rest~List U8, ends rest
    ensures pieces (groups_onto bs rest) == Some (End bs (zone_of rest))
    proof
        match bs
            a :: b :: more ->
                let g = a * 256 + b
                have g / 256 == a and g % 256 == b
                if more == []
                    have element_hex g rest
                    have bs == [a, b]
                else
                    # Before `element_hex`, whose facts about `element`
                    # and `hex_onto` would cost proving `more`'s length.
                    have groups_head more rest
                    have element_hex g (':' :: groups_onto more rest)
                    have pieces_end more rest
            _              -> auto

# `pieces` reads back the groups `groups_onto` writes before `::`.
lemma pieces_gap bs after : bs~List U8, list.length bs >= 2, list.length bs % 2 == 0, after~List U8
    ensures pieces (groups_onto bs (':' :: ':' :: after)) == Some (Gap bs after)
    proof
        match bs
            a :: b :: more ->
                let g = a * 256 + b
                have g / 256 == a and g % 256 == b
                if more == []
                    have element_hex g (':' :: ':' :: after)
                    have bs == [a, b]
                else
                    have groups_head more (':' :: ':' :: after)
                    let tail = groups_onto more (':' :: ':' :: after)
                    have element_hex g (':' :: tail)
                    have pieces_group (hex_onto g (':' :: tail)) [a, b] tail
                    have pieces_gap more after
            _              -> auto

# Whether every byte of `ds` is a digit (a hexadecimal one if `hex`).
fn all_accept hex ds -> r : hex~Bool, ds~List U8, r~Bool
    match ds
        []        -> True
        d :: rest -> accepts hex d and all_accept hex rest

# A run of digits takes digits to the end.
lemma run_all hex ds : hex~Bool, ds~List U8, all_accept hex ds
    ensures run hex ds == (ds, [])
    proof
        match ds
            []        -> auto
            _ :: rest -> have run_all hex rest

# `decimal_onto` writes digits.
lemma decimal_digits n acc : n~Nat, acc~List U8, all_accept False acc
    ensures all_accept False (decimal_onto n acc) and decimal_onto n acc != []
    proof
        if n < 10
            auto
        else
            have decimal_digits (n / 10) ('0' + n % 10 :: acc)

# `decimal_onto` writes the digits, then `acc`.
lemma decimal_split n acc : n~Nat, acc~List U8
    ensures decimal_onto n acc == decimal_onto n [] ++ acc
    proof
        if n < 10
            auto
        else
            let d = '0' + n % 10
            have decimal_split (n / 10) (d :: acc)
            have decimal_split (n / 10) [d]
            have list.append_assoc (decimal_onto (n / 10) []) [d] acc

# Reading digits after more digits.
lemma dec_append a xs ys : a~Nat, xs~List U8, ys~List U8
    ensures dec_from a (xs ++ ys) == dec_from (dec_from a xs) ys
    proof
        match xs
            []        -> auto
            x :: rest -> have dec_append (a * 10 + digit_value x) rest ys

# `dec_from` reads back what `decimal_onto` writes.
lemma decimal_value n : n~Nat
    ensures dec_from 0 (decimal_onto n []) == n
    proof
        if n < 10
            auto
        else
            let d = '0' + n % 10
            have decimal_split (n / 10) [d]
            have dec_append 0 (decimal_onto (n / 10) []) [d]
            have decimal_value (n / 10)

# `with_zone` reads back the zone `zone_onto` writes.
lemma zone_back bs zone : bs~List U8, zone~U32
    ensures with_zone bs (zone_of (zone_onto zone [])) == Some (bs, zone)
    proof
        if zone == 0
            auto
        else
            have decimal_digits zone []
            have run_all False (decimal_onto zone [])
            have decimal_value zone

# `k` zero bytes that start `ys`, and the rest of `ys`, are `ys`.
lemma zeros_back k ys : k~Nat, ys~List U8, zeros_first k ys
    ensures zeros k ++ list.drop k ys == ys
    proof
        if k == 0
            auto
        else
            match ys
                _ :: rest -> have zeros_back (k - 1) rest
                []        -> auto

# Dropping `a`, then `b`, drops `a + b`.
lemma drop_drop a b xs : a~Nat, b~Nat, xs~List U8
    ensures list.drop (a + b) xs == list.drop b (list.drop a xs)
    proof
        if a == 0
            auto
        else
            match xs
                _ :: rest -> have drop_drop (a - 1) b rest
                []        -> auto

# The bytes before a run of zero groups, the zeros, and the bytes after it
# are the address.
lemma gap_back bs s l : bs~List U8, s~Nat, l~Nat, zero_run bs (Some (s, l))
    ensures list.take (2 * s) bs ++ (zeros (2 * l) ++ list.drop (2 * (s + l)) bs) == bs
    proof
        let after = list.drop (2 * s) bs
        have zeros_back (2 * l) after
        have drop_drop (2 * s) (2 * l) bs
        have list.take_drop (2 * s) bs

# `pieces` reads back an IPv4 address `dotted_onto` writes at the end.
lemma pieces_dotted q rest : q~List U8, list.length q == 4, rest~List U8, ends rest
    ensures pieces (dotted_onto q rest) == Some (End q (zone_of rest))
    proof
        have element_dotted q rest

# After `::`, `after_gap` reads back the groups `groups_onto` writes.
lemma after_gap_back h tl z : h~List U8, tl~List U8, list.length tl % 2 == 0, z~List U8, ends z
    ensures after_gap h (groups_onto tl z) == filled h tl (zone_of z)
    proof
        if list.length tl >= 2
            have pieces_end tl z
            have groups_head tl z
        else
            have tl == []
            match z
                []     -> auto
                _ :: _ -> auto

# What `ip_of` needs of an IPv6 address's text: `v6_of` reads it back, and
# it doesn't read as an IPv4 address.
fn v6_reads xs bs zone -> r : xs~List U8, bs~List U8, zone~U32, r~Bool
    let quad = match element xs
        Some (q, []) -> list.length q == 4
        _            -> False
    v6_of xs == Some (bs, zone) and not quad

# An IPv4 address's text starts with a digit, not `:`.
lemma dotted_head q rest : q~List U8, list.length q == 4, rest~List U8
    ensures match dotted_onto q rest
        x :: _ -> x != ':'
        []     -> False
    proof
        match q
            [a, b, c, d] ->
                have a < 10 or (a < 100 and a / 10 < 10) or a / 100 < 10
            _            -> auto

# An IPv4-mapped address's text reads back.
lemma mapped_back bs zone : bs~List U8, list.length bs == 16, list.take 12 bs == MAPPED, zone~U32
    ensures v6_reads (v6_onto bs (zone_onto zone [])) bs zone
    proof
        let z = zone_onto zone []
        let q = list.drop 12 bs
        let d = dotted_onto q z
        let f = 'f'
        let text = f :: f :: f :: f :: ':' :: d
        have hex_onto 65535 (':' :: d) == text
        have element_hex 65535 (':' :: d)
        have dotted_head q z
        have pieces_dotted q z
        have pieces_group text [255, 255] d
        have pieces text == Some (End ([255, 255] ++ q) (zone_of z))
        have v6_onto bs z == ':' :: ':' :: text
        have after_gap [] text == filled [] ([255, 255] ++ q) (zone_of z)
        have v6_of (':' :: ':' :: text) == after_gap [] text
        have list.take_drop 12 bs
        have zeros 10 ++ [255, 255] == MAPPED
        have list.append_assoc (zeros 10) [255, 255] q
        have filled_gap [] ([255, 255] ++ q) (zone_of z) bs 5
        have zone_back bs zone
        have run_stops True (':' :: ':' :: text)
        have element (':' :: ':' :: text) == None

# `filled` puts back the zeros between the groups before and after `::`.
lemma filled_gap h tl z bs l : h~List U8, tl~List U8, z~Option (List U8), bs~List U8, l~Nat, l >= 1,
                               list.length h + list.length tl + 2 * l == 16, h ++ (zeros (2 * l) ++ tl) == bs
    ensures filled h tl z == with_zone bs z
    proof
        auto

# An IPv6 address's text reads back.
lemma v6_back bs zone : bs~List U8, list.length bs == 16, zone~U32
    ensures v6_reads (v6_onto bs (zone_onto zone [])) bs zone
    proof
        let z = zone_onto zone []
        have zone_back bs zone
        if list.take 12 bs == MAPPED
            have mapped_back bs zone
        else
            match gap bs 0 None
                None        ->
                    have v6_onto bs z == groups_onto bs z
                    have pieces_end bs z
                    have groups_head bs z
                    have v6_of (groups_onto bs z) == with_zone bs (zone_of z)
                    match bs
                        a :: b :: more ->
                            have more != []
                            have groups_onto bs z == hex_onto (a * 256 + b) (':' :: groups_onto more z)
                            have element_hex (a * 256 + b) (':' :: groups_onto more z)
                        _              -> auto
                Some (s, l) ->
                    let h = list.take (2 * s) bs
                    let tl = list.drop (2 * (s + l)) bs
                    let t = groups_onto tl z
                    have zero_run bs (Some (s, l))
                    have list.length tl + 2 * (s + l) == 16 and list.length h == 2 * s
                    have v6_onto bs z == gapped_onto bs s l z
                    have gapped_onto bs s l z == groups_onto h (':' :: ':' :: t)
                    have gap_back bs s l
                    have after_gap_back h tl z
                    have filled_gap h tl (zone_of z) bs l
                    if s == 0
                        have h == []
                        have run_stops True (':' :: ':' :: t)
                        have v6_of (':' :: ':' :: t) == after_gap [] t
                        have groups_onto h (':' :: ':' :: t) == ':' :: ':' :: t
                        have element (':' :: ':' :: t) == None
                    else
                        have pieces_gap h t
                        have groups_head h (':' :: ':' :: t)
                        have v6_of (groups_onto h (':' :: ':' :: t)) == after_gap h t
                        match h
                            a :: b :: more ->
                                if more == []
                                    have element_hex (a * 256 + b) (':' :: ':' :: t)
                                else
                                    have element_hex (a * 256 + b) (':' :: groups_onto more (':' :: ':' :: t))
                            _              -> auto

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

# When a connection's reads and writes stop. A read or write once its
# deadline has passed, or one that would wait past it, gives `Err TimedOut`
# and hands the connection back, still usable: so a deadline bounds a whole
# phase, however the bytes arrive.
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
    TimedOut                                 # a deadline passed
    Stopped                                  # a Stopper stopped it
    Denied                                   # the system forbids it (a privileged port, say)
    Refused                                  # nothing listens at the address
    Reset                                    # the peer went away
    Aborted                                  # the peer gave up before `accept` took the connection: retry
    Unreachable                              # no route to the network or host
    AddrInUse                                # something already listens at the address
    AddrUnavailable                          # the address isn't this machine's
    Exhausted                                # out of descriptors or memory: back off
    NoSuchHost                               # the resolver found no address for the name
    ResolveFailed reason : reason~String     # the resolver failed (perhaps for now)
    Other code           : code~Nat          # a system error this list doesn't name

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
