module folded_over_applied

# A call given more arguments than its function takes, on known ones, is
# that call computed when compiling, its value then applied to the rest:
# `adder 3 x` applies `adder 3`'s closure, static data, to `x`, as
# `by_let` does. `adder` is recursive, so it isn't inlined: the call is
# folded. `x` is chosen when the program runs (`blackbox`).

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn adder n -> f : n~Nat, f~(Int -> Int)
    decreasing n
    if n == 0 then \x -> x else plus_one (adder (n - 1))

fn plus_one g -> f : g~(Int -> Int), f~(Int -> Int)
    \x -> g x + 1

fn by_arg x -> y : x~Int, y~Int
    adder 3 x

fn by_let x -> y : x~Int, y~Int
    let f = adder 3
    f x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (by_arg (blackbox 1))) sys.term
        terminal.print_line (debug (by_let (blackbox 1))) sys.term
        pure Success
