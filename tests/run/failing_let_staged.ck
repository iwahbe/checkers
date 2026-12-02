module failing_let_staged

# A `let` whose value is a call that fails when compiling stays a `let` in a
# function staging expands a call in: it is computed when the function is
# called, before its action runs, so the runtime error comes first and
# `after` is never printed.

import std.system (System, ExitCode)
import std.io (Io)
import std.string (debug)
import std.terminal (Term)

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Int, b~Int, 1 <= b, r~Int
    a / b

fn scale n x -> y : n~comptime Nat, x~Int, y~Int
    x * n

fn by_let x t -> r : x~Int, t~Term, r~Io Int
    have positive 0
    let q = quot 7 0
    do
        terminal.print_line "after" t
        pure (scale 2 x + q)

export fn main args sys -> code : args~List String, sys~System, code~Io ExitCode
    do
        n <- by_let 1 sys.term
        terminal.print_line (debug n) sys.term
        pure Success
