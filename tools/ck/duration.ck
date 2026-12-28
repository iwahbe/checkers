# duration.ck — durations as the build tool reads them (SPEC §15.7): every
# duration `checkers` takes is read here. The syntax is Go's
# `time.ParseDuration`: one or more decimal numbers, each with an optional
# fraction and a unit, added: `ns`, `us` (or `µs`), `ms`, `s`, `m`, `h`
# (`90s`, `1h30m`, `1.5m`, `250ms`). `0` alone is no time.
module ck.duration

import std.bytes
import std.string (debug)
import std.string

# Nanoseconds in each unit, longest names first so `ms` isn't read as `m`.
let UNITS = [(b"ns", 1), (b"us", 1000), (b"\xc2\xb5s", 1000), (b"\xce\xbcs", 1000), (b"ms", 1000000),
             (b"s", 1000000000), (b"m", 60000000000), (b"h", 3600000000000)]

# The duration `b` writes, in nanoseconds; `None` if it isn't one. A
# fraction finer than a nanosecond is dropped.
internal partial fn parse b -> r : b~Bytes, r~Option Nat
    if b == b"0" then Some 0 else if len b == 0 then None else terms b 0 0

partial fn terms b i acc -> r : b~Bytes, i~Nat, acc~Nat, r~Option Nat
    if i >= len b
        Some acc
    else
        let (whole, j) = digits b i 0
        let (frac, scale, k) = if j < len b and b[j] == '.' then fraction b (j + 1) 0 1 else (0, 1, j)
        if k == i or (j == i and k == j + 1)
            None
        else
            match unit b k UNITS
                None              -> None
                Some (ns, length) -> terms b (k + length) (acc + whole * ns + frac * ns / (if scale == 0 then 1 else scale))

# The digits from `i`: their value, and where they end.
partial fn digits b i acc -> r : b~Bytes, i~Nat, acc~Nat, r~(Nat, Nat)
    if i < len b and '0' <= b[i] and b[i] <= '9' then digits b (i + 1) (acc * 10 + (b[i] - '0')) else (acc, i)

# The digits after a `.`: their value, ten to the power of how many, and
# where they end.
partial fn fraction b i acc scale -> r : b~Bytes, i~Nat, acc~Nat, scale~Nat, r~(Nat, Nat, Nat)
    if i < len b and '0' <= b[i] and b[i] <= '9'
        fraction b (i + 1) (acc * 10 + (b[i] - '0')) (scale * 10)
    else
        (acc, scale, i)

# The unit written at `i`: its nanoseconds, and how many bytes it takes.
partial fn unit b i units -> r : b~Bytes, i~Nat, units~List (Bytes, Nat), r~Option (Nat, Nat)
    match units
        []                 -> None
        (name, ns) :: rest ->
            if bytes.matches_at b i name and not (name == b"m" and bytes.matches_at b i b"ms")
                Some (ns, len name)
            else
                unit b i rest

test whole_units -> ok : ok~Bool, ok
    parse b"1h30m" == Some 5400000000000 and parse b"90s" == Some 90000000000 and parse b"250ms" == Some 250000000

test fractions -> ok : ok~Bool, ok
    parse b"1.5m" == Some 90000000000 and parse b".5s" == Some 500000000 and parse b"2us" == Some 2000

test not_durations -> ok : ok~Bool, ok
    parse b"5" == None and parse b"" == None and parse b"1x" == None and parse b"." == None and parse b"0" == Some 0

# Any number of milliseconds and seconds written read back as their sum.
test sums ms s -> ok : ms~Nat, s~Nat, ok~Bool, ok
    parse (string.bytes (debug s ++ "s" ++ debug ms ++ "ms")) == Some (s * 1000000000 + ms * 1000000)
