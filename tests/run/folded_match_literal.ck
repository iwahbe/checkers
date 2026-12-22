module folded_match_literal

# A `match` with literal patterns on a value folding computes is its arm,
# whatever form the value takes: `"ab" ++ "c"` is a string laid out as
# static data, `pow 2 70` a number past a word. Each arm adds the number of
# arguments, so only it is left to run.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn pow b e -> r : b~Int, e~Nat, r~Int
    decreasing e
    if e == 0 then 1 else b * pow b (e - 1)

fn word s n -> r : s~String, n~Int, r~Int
    match s
        "abc" -> n + 1
        _     -> n

fn number k n -> r : k~Int, n~Int, r~Int
    match k
        1180591620717411303424 -> n + 2
        _                      -> n

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (word ("ab" ++ "c") (len args))) sys.term
        terminal.print_line (debug (number (pow 2 70) (len args))) sys.term
        pure Success
