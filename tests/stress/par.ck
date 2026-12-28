module par_stress

# `par` inside a deep recursion: more parallel components than threads.
# The result is the sequential one.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (debug)

fn fib n -> r : n~Nat, r~Nat
    decreasing n
    if n < 2
        n
    else
        let (a, b) = par (fib (n - 1), fib (n - 2))
        a + b

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term } = sys
    do
        terminal.print_line ("fib 20 = " ++ debug (fib 20)) term
        pure Success
