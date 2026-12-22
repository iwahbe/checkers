module main_inferred

# `main`'s types, left out, are #517's.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

export fn main args sys -> code
    do
        let System { term } = sys
        terminal.print_line (debug (len args)) term
        pure Success
