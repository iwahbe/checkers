module fn_copies_error

# A runtime error in a lambda that a copy of a function specialized to it
# (§14) runs names the function the lambda is written in. The subtraction
# rests on an `admit`, so it is checked (§13.3); `blackbox` keeps its
# value from being known when compiling, where its failure is an error.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn apply f x -> r : f~(Nat -> Nat), x~Nat, r~Nat
    f x

lemma zero n : n~Nat
    ensures n == 0
    proof
        admit

fn less n -> r : n~Nat, r~Nat
    have zero n
    apply (\x -> x - n) 10

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "before" sys.term
        terminal.print_line (debug (less (blackbox 12))) sys.term
        pure Success
