module big_static_distinct

# 2^70, and 2^70 + 2^68 + 2^63: two numbers past a machine word, two objects.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = len args
        terminal.print_line (debug (n + 1180591620717411303424)) sys.term
        terminal.print_line (debug (n + 1484962897933618905088)) sys.term
        pure Success
