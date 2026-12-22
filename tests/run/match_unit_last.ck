module match_unit_last

# A `match` that takes a pair's last field, `()`, apart too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn unit_last p -> r : p~(Int, ()), r~Int
    match p
        (a, ()) -> a

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (unit_last (blackbox (7, ())))) sys.term
        pure Success
