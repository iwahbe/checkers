# Standard output and error each have `print_line`, `write` and
# `write_bytes`, and each stream's writes, through these and through its
# `File`, come out in the order they were made.
module terminal_both

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.files

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line "out 1" term
        terminal.eprint_line "err 1" term
        terminal.write "out 2, " term
        terminal.ewrite "err 2, " term
        terminal.write_bytes b"out 3\n" term
        terminal.ewrite_bytes b"err 3\n" term
        out <- terminal.stdout term
        (_, out) <- files.write_bytes b"out 4\n" out
        err <- terminal.stderr term
        (_, err) <- files.write_bytes b"err 4\n" err
        terminal.write_bytes b"out 4b\n" term
        terminal.ewrite_bytes b"err 4b\n" term
        (_, out) <- files.write_line "out 5" out
        (_, err) <- files.write_line "err 5" err
        _ <- files.close out
        _ <- files.close err
        pure Success
