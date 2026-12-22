module unroll

# Recursion on a known value unrolls in a release build where the values
# show that it ends (SPEC §8.9): `power`'s `decreasing n` is computed from
# `n = 3`, then 2, 1 and 0, so `power 3 x` is three multiplications in
# `main`. `walk`'s known `k` grows at each step, and the recursion ends on
# `i`, which `src` decides at run time: it stays a loop. A development
# build doesn't unroll: `power 3 x` calls a copy for `n = 3`, which calls
# `power` itself.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn power n x -> y : n~Nat, x~Int, y~Int
    decreasing n
    if n == 0 then 1 else x * power (n - 1) x

fn walk k src i -> n : k~Nat, src~Bytes, i~Nat, i <= len src, n~Nat
    decreasing len src - i
    if i == len src then k else walk (k + 1) src (i + 1)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let x = blackbox 2
    let src = blackbox b"abc"
    do
        terminal.print_line (debug (power 3 x) ++ " " ++ debug (walk 0 src 0)) sys.term
        pure Success
