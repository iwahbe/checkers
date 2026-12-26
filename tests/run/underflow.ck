module underflow

# A `Nat` subtraction proved only from an `admit` is checked at run time
# (§13.3): going below zero stops the program. `blackbox` keeps the value
# from being known when compiling, where the failure is an error.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

lemma at_least n : n~Nat
    ensures n >= 3
    proof
        admit

fn steps n -> m : n~Nat, m~Nat
    have at_least n
    n - 3

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "before" sys.term
        terminal.print_line (debug (steps (blackbox 2))) sys.term
        pure Success
