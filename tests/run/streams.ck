# Standard input, output and error as files (#611): read a line, exactly n
# bytes, some bytes and the rest; handles share the streams' buffers with
# `print_line`, so output stays in order.
module streams

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.files
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        input <- terminal.stdin term
        (header, input) <- files.read_line input
        (body, input) <- files.read_exactly 5 input
        (some, input) <- files.read_some 3 input
        (rest, input) <- files.read_rest input
        (tail, input) <- files.read_rest input
        _ <- files.close input
        terminal.print_line (debug header) term
        terminal.print_line (debug body ++ " " ++ debug some ++ " " ++ debug rest ++ " " ++ debug tail) term
        out <- terminal.stdout term
        (w, out) <- files.write_bytes b"one, " out
        terminal.print_line "two" term
        (_, out) <- files.write_line "three" out
        _ <- files.close out
        err <- terminal.stderr term
        (e, err) <- files.write_bytes b"to stderr\n" err
        _ <- files.close err
        terminal.print_line (debug w ++ " " ++ debug e) term
        pure Success
