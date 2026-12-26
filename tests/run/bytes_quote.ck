module bytes_quote

# `bytes.quote` writes bytes as the literal that is them.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.bytes
import std.terminal
import std.collection.array
import std.hint (blackbox)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (bytes.quote (blackbox b"")) sys.term
        terminal.print_line (bytes.quote (blackbox b"a \"b\" \\ 'c'\n\r\t")) sys.term
        terminal.print_line (bytes.quote (array.init (blackbox 256) (\i -> i))) sys.term
        pure Success
