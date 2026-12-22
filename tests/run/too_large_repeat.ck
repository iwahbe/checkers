# An array too large to allocate is the runtime's `out of memory` (#667, #25):
# 2^61 elements, where a Rust `Vec` panicked with `capacity overflow`.
module too_large_repeat

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = array.repeat 2305843009213693952 7
        terminal.print_line (debug (len xs)) sys.term
        pure Success
