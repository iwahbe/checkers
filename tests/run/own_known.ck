module own_known

# A value computed by a function of the module being checked is known at
# compile time once that function is proved, as an imported function's is:
# `i % SIZE` and `i % size 256` are below 256, so each array is packed one
# byte per element (tests/array_layout.rs measures it), as for `i % 256`. `size` calls a
# sealed function, so the prover sees only that it is a `Nat`: the divisor is
# tested before it is used.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.collection.array

fn size k -> r : k~Nat, r~Nat
    count (array.repeat k 7) 7

let SIZE = size 256

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let by_constant = \i -> if 0 < SIZE then i % SIZE else 0
        terminal.print_line (debug (array.init 4 by_constant)) sys.term
        let by_call = \i -> if 0 < size 256 then i % size 256 else 0
        terminal.print_line (debug (array.init 4 by_call)) sys.term
        terminal.print_line (debug (array.init 4 (\i -> i % 256))) sys.term
        pure Success
