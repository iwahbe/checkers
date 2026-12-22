module terminal_lines

# `terminal.read_line` gives each line's bytes as they are, without the
# `\n`, and `None` at the end of input.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.files
import std.string (debug)

partial fn lines term -> r : term~Term, r~Io Unit
    do
        line <- terminal.read_line term
        match line
            Ok (Some l) ->
                do
                    terminal.print_line (debug l) term
                    lines term
            Ok None     -> terminal.print_line "the end" term
            Err e       -> terminal.print_line ("read failed: " ++ files.describe e) term

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        lines sys.term
        pure Success
