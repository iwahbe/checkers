module print_args

# `main` gets the command-line arguments after the file name, as bytes.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug args) sys.term
        pure Success
