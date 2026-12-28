module main_let_name

# `let main` names a function: neither is unused, and `main` keeps its name
# (#668).

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal

fn go args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "ran" sys.term
        pure Success

export let main = go
