module uncovered

# A `match` without the cases that can't occur (#633) runs as any other.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn head xs -> r : xs~List Int, xs != [], r~Int
    match xs
        x :: _ -> x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (head [7, 8])) sys.term
        pure Success
