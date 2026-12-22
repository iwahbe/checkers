# Writing to standard input is a runtime error with a plain message.
module streams_misuse

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.files
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        input <- terminal.stdin term
        (r, input) <- files.write_bytes b"x" input
        terminal.print_line (debug r) term
        (_, input) <- files.write_line "x" input
        _ <- files.close input
        pure Success
