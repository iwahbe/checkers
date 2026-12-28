module len_runtime_type

# A class's function at a known instance, at a type known only when the
# program runs: `len [x]` calls the list instance's `len`, which shows
# nothing of `x`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn counted b x -> n : b~Bool, x~(if b then U8 else Int), n~Nat
    len [x, x]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        terminal.print_line (debug (counted True 200)) term
        terminal.print_line (debug (counted False (-3))) term
        pure Success
