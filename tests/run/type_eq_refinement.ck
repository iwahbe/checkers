module type_eq_refinement

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string (debug)

# Two types of the same values, one with constant bounds (its arrays are
# packed) and one whose bounds nothing computes: a value of the one is a
# value of the other when the program runs too.
type Packed = n~Int, 0 <= n, n < 256
type Plain = n~Int, not (n < 0), n * 2 <= 511

enum W t : t~Type
    Known xs : xs~Array Packed, t == Packed
    Any xs   : xs~Array t

fn as_plain w -> r : w~W Packed, r~W Plain
    w

fn doubled w -> r : w~W t, r~Array t
    match w
        Known xs -> xs ++ xs
        Any xs   -> xs ++ xs

fn total w -> r : w~W Plain, r~Int
    match w
        Known xs -> sum xs
        Any xs   -> sum xs

fn sum xs -> r : xs~Array Plain, r~Int
    match xs
        a :: b :: _ -> a + b
        _           -> 0

export fn main args sys -> code
    let System { term } = sys
    let known = as_plain (Known (array.from [200, 55]))
    let any = as_plain (Any (array.from [200, 55]))
    do
        terminal.print_line (debug (doubled known, doubled any)) term
        terminal.print_line (debug (total known, total any)) term
        terminal.print_line (debug (doubled known == doubled any)) term
        pure Success
