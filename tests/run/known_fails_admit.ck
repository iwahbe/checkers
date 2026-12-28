module known_fails_admit

# A known value whose computation fails when compiling, in a program that
# relies on an `admit` (SPEC §8.9): `ckc build` reports the error at the
# operation, as `ckc check` does, and doesn't run the program.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Nat, b~Nat, 1 <= b, r~Nat
    a / b

fn scale n x -> y : n~Nat, x~Int, y~Int
    x * n

fn by_arg x -> r : x~Int, r~Int
    have positive 0
    scale (quot 7 0) x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (by_arg 1)) sys.term
        pure Success
