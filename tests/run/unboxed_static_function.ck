module unboxed_static_function

# A function whose results are partial applications known when compiling
# is not returned as parts (§14): a function is neither a constructor nor
# a tuple, though it is an object with fields too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn add a b -> r : a~Int, b~Int, r~Int
    a + b

fn pick n -> r : n~Nat, r~(Int -> Int)
    if n == 0 then add 1 else pick (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let _ = pick (len args)
    let f = pick (len args)
    do
        terminal.print_line (debug (f 10)) sys.term
        pure Success
