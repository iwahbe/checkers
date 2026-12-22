module folded_distinct

# Two calls computed when compiling that differ only in a constructor
# without fields each have their own value: one `False`, one `True`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.collection.list

enum Tag
    Left
    Right

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (contains [Right] Left)) sys.term
        terminal.print_line (debug (contains [Right] Right)) sys.term
        pure Success
