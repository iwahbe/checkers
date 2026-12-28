# An array too large to allocate (#667, #25): a count that doesn't fit a
# machine word.
module too_large_count

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = array.repeat 1000000000000000000000000000000 7
        terminal.print_line (debug (len xs)) sys.term
        pure Success
