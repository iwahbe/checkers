module at_compare

# Code put into a function from another (`near` and `wrap` inlined, each
# with a `%` that could fail) gives the same results as the same code
# written there, at the edges of small integers too. `pick` and `step` are
# too big to be inlined themselves, and each function is called from two
# places (`line` and `line_again`), so it stays a function of its own.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.hint (blackbox)

fn near x y -> r : x~Int, y~Int, r~Bool
    x % 7 <= y

fn pick x y -> r : x~Int, y~Int, r~Int
    if near x y then (if near y x then 0 else x) else (if near 0 y then y else x)

fn pick_int x y -> r : x~Int, y~Int, r~Int
    if x % 7 <= y then (if y % 7 <= x then 0 else x) else (if 0 % 7 <= y then y else x)

fn wrap x -> r : x~Int, r~Int
    x % 5

fn step x y -> r : x~Int, y~Int, r~Int
    (wrap x + 1) * (wrap y + 2) + (wrap x - wrap y)

fn step_int x y -> r : x~Int, y~Int, r~Int
    (x % 5 + 1) * (y % 5 + 2) + (x % 5 - y % 5)

fn line a b sys : a~Int, b~Int, sys~System
    let s = debug (pick a b) ++ " " ++ debug (pick_int a b) ++ " " ++ debug (step a b) ++ " " ++ debug (step_int a b)
    terminal.print_line s sys.term

fn line_again a b sys : a~Int, b~Int, sys~System
    let s = debug (pick a b) ++ " " ++ debug (pick_int a b) ++ " " ++ debug (step a b) ++ " " ++ debug (step_int a b)
    terminal.print_line s sys.term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        # Given through `blackbox`, or the calls would be computed when compiling.
        line (blackbox 3) (blackbox 4) sys
        line (blackbox 4) (blackbox 3) sys
        line (blackbox (-5)) (blackbox (-5)) sys
        line_again (blackbox 4611686018427387904) (blackbox 4611686018427387903) sys
        line_again (blackbox (-4611686018427387905)) (blackbox 0) sys
        pure Success
