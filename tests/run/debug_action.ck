module debug_action

# `debug` shows an action as `<action>`, wherever it is: by itself, inside
# another value, through generic code. What it would do isn't shown.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal

fn shown x -> s : x~a, s~String
    debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let act = terminal.print_line "x" sys.term
    do
        terminal.print_line (debug act) sys.term
        terminal.print_line (debug (Some act, 1)) sys.term
        terminal.print_line (shown [act, act]) sys.term
        pure Success
