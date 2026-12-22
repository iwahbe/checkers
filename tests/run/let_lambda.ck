module let_lambda

# A function whose body binds a number or a variable with `let`, or
# matches, and then gives a lambda takes only its own parameters (or none):
# called with them, it gives the closure; with one more, the closure is
# applied to it.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn by_number a -> r : a~Int, r~(Int -> Int)
    let k = 5
    \x -> x - a - k

fn by_none -> r : r~(Int -> Int)
    let k = 5
    \x -> x - k

fn by_variable a -> r : a~Int, r~(Int -> Int)
    let k = a
    \x -> x - a - k

fn by_match a o -> r : a~Int, o~Option Int, r~(Int -> Int)
    match o
        None   -> \x -> x - a
        Some p -> \x -> x - a - p

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = len args
        let f = by_number (n + 1)
        terminal.print_line (debug (f 100)) sys.term
        terminal.print_line (debug (by_number (n + 1) 100)) sys.term
        terminal.print_line (debug (by_number 1 100)) sys.term
        terminal.print_line (debug (by_none (n + 100))) sys.term
        let g = by_variable (n + 1)
        terminal.print_line (debug (g 100)) sys.term
        terminal.print_line (debug (by_variable (n + 1) 100)) sys.term
        terminal.print_line (debug (by_match n (Some 1) 10)) sys.term
        terminal.print_line (debug (by_match n None 10)) sys.term
        pure Success
