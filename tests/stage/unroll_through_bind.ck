module unroll_through_bind

# Recursion on known values through the copies of `Monad Io.bind` made for
# its known continuations unrolls (SPEC §8.9): a copy made for a known
# function, called with known values, runs its code in place, so `n - 1`
# reaches the call of `count` in it. `count` steps once per call, so
# `count 3 term` unrolls by `decreasing n`.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.terminal (Term)

fn count n term -> r : n~Nat, term~Term, r~Io Nat
    decreasing n
    if n == 0
        pure 0
    else
        do
            terminal.print_line "step" term
            k <- count (n - 1) term
            pure (k + n)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term } = sys
    do
        k <- count 3 term
        terminal.print_line "counted" term
        terminal.print_line "twice" term
        pure (if k == 6 then Success else Failure 1)
