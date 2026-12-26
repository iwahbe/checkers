module known_layout

# An array of values bounded by a value known at compile time is laid out as
# for the same bound written as a literal: `i % math.pow 2 8` is below 256,
# as is `i % count (array.repeat 256 7) 7` (a sealed function's
# value), so each array is packed one byte per element (tests/array_layout.rs
# measures it) and holds the same numbers.
# The prover sees a sealed function's postconditions only, so the divisor is
# tested before it is used.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.collection.array
import std.math

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (array.init 4 (\i -> i % math.pow 2 8))) sys.term
        let count = \i -> if 0 < count (array.repeat 256 7) 7 then i % count (array.repeat 256 7) 7 else 0
        terminal.print_line (debug (array.init 4 count)) sys.term
        terminal.print_line (debug (array.init 4 (\i -> i % 256))) sys.term
        pure Success
