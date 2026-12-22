module match_after_unit

# A `match` on a pair inside a `match` on `()`, on the variable bound just
# before: the pair's fields are read from the pair.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn after_unit u p -> r : u~(), p~(Int, Int), r~Int
    match u
        () -> match p
            (a, b) -> a - b

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (after_unit (blackbox ()) (blackbox (7, 2)))) sys.term
        pure Success
