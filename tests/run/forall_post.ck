# A function whose postcondition has a `forall` runs as any does.
module forall_post

import std.collection.array
import std.io (Io)
import std.system (System, ExitCode, Success)
import std.string (debug)
import std.terminal

fn clear xs i -> r : xs~Array Int, i~Nat, i < len xs, r~Array Int, len r == len xs,
                     r[i] == 0, forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i 0

# Run when compiling.
lemma cleared
    ensures (clear (array.from [1, 2, 3]) 1)[2] == 3

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (clear (array.from [1, 2, 3]) 1)) sys.terminal
        pure Success
