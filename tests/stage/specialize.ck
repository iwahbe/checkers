module specialize

# A known argument that changes where the recursion isn't shown to end
# (`i`) is left out of the copy for the step (SPEC §8.9). What is left,
# `count[c = 10]`, only passes `c` on, deciding nothing with it: it doesn't
# pay, so it calls `count` itself, which loops.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string
import std.string (debug)

fn count c src i -> n : c~Nat, src~Bytes, i~Nat, i <= len src, n~Nat
    decreasing len src - i
    if i == len src
        0
    else if src[i] == c
        1 + count c src (i + 1)
    else
        count c src (i + 1)

# Two calls with the same byte share one function; another byte gets its own.
fn newlines src -> n : src~Bytes, n~Nat
    count 10 src 0

fn lines_and_spaces src -> n : src~Bytes, n~Nat
    count 10 src 0 + count 32 src 0

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let text = string.bytes "one two\nthree\n"
    do
        terminal.print_line (debug (newlines text) ++ " " ++ debug (lines_and_spaces text)) sys.term
        pure Success
