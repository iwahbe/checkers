module folded_function

# An operation computed when compiling whose value is a function is static
# data: `adder 1` and `adder 2` are each a lambda's closure laid out in the
# program, as the constants `by_hand` returns are; and so are
# `twice (plus 10)` and `twice (plus 20)`, a function given one argument, as
# the constants `by_hand_partial` returns are. Equal values are one object.
# Each function chooses its result when it runs (`blackbox`), so it returns
# a closure, rather than taking the closure's parameter too.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn adder n -> f : n~Int, f~(Int -> Int)
    \x -> x + n

fn pick b -> f : b~Bool, f~(Int -> Int)
    if blackbox b then adder 1 else adder 2

let ADD_ONE = adder 1

let ADD_TWO = adder 2

fn by_hand b -> f : b~Bool, f~(Int -> Int)
    if blackbox b then ADD_ONE else ADD_TWO

fn plus a b -> c : a~Int, b~Int, c~Int
    a + b

fn twice f -> g : f~(Int -> Int), g~(Int -> Int)
    f

fn pick_partial b -> f : b~Bool, f~(Int -> Int)
    if blackbox b then twice (plus 10) else twice (plus 20)

let PLUS_TEN = plus 10

let PLUS_TWENTY = plus 20

fn by_hand_partial b -> f : b~Bool, f~(Int -> Int)
    if blackbox b then PLUS_TEN else PLUS_TWENTY

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ((pick True) 3)) sys.term
        terminal.print_line (debug ((pick_partial False) 3)) sys.term
        terminal.print_line (debug ((by_hand True) 3)) sys.term
        terminal.print_line (debug ((by_hand_partial False) 3)) sys.term
        pure Success
