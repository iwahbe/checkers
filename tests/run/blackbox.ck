module blackbox

# A value given through `blackbox` is not known when compiling: `blackbox
# 2 + 3` is added when the program runs, while `2 + 3` is computed when
# compiling.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (blackbox 2 + 3)) sys.term
        terminal.print_line (debug (2 + 3)) sys.term
        pure Success
