# `traverse` and `sequence` at each monad of the standard library, over a
# list, a string and an array, `map2` and `pure` at a type parameter, and
# `traverse`'s default at a program's own applicative, its laws proved with
# nothing written.
module traverse

import std.system (System, ExitCode, Success)
import std.io (Io, IoResult)
import std.io
import std.terminal (Term)
import std.terminal
import std.string (debug)
import std.collection.array
import std.char
import std.collection.list

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

fn even n -> r : n~Int, r~Result String Int
    if n % 2 == 0 then Ok n else Err ("odd: " ++ debug n)

fn around n -> r : n~Int, r~List Int
    [n - 1, n + 1]

fn digit c -> r : c~Char, r~Option Int
    if c'0' <= c and c <= c'9' then Some (char.code c - char.code c'0') else None

# Prints `n` and gives it doubled.
fn say n term -> r : n~Int, term~Term, r~Io Int
    do
        terminal.print_line ("say " ++ debug n) term
        pure (n * 2)

# Prints `n`, and stops at a negative one.
fn say_ok n term -> r : n~Int, term~Term, r~IoResult String Int
    if n < 0
        io.fail ("negative: " ++ debug n)
    else
        io.lift (say n term)

# A value in a box: an applicative that takes `traverse`'s default.
record Box a
    value~a

instance Functor Box
    fn fmap g bx
        Box (g bx.value)

instance Applicative Box
    fn pure x
        Box x
    fn map2 g ba bb
        Box (g ba.value bb.value)

# The sum of two computations, at any applicative.
fn add x y -> r : Applicative m, x~m Int, y~m Int, r~m Int
    map2 (\a b -> a + b) x y

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line (debug (traverse half [2, 4, 6])) term
        terminal.print_line (debug (traverse half [2, 3, 6])) term
        terminal.print_line (debug (traverse half (drop 3 [2, 4, 6]))) term
        terminal.print_line (debug (traverse even [2, 3, 5])) term
        terminal.print_line (debug (traverse around [10, 20])) term
        terminal.print_line (debug (traverse digit "2026")) term
        terminal.print_line (debug (traverse digit "20x6")) term
        terminal.print_line (debug (traverse half (array.from [8, 12]))) term
        terminal.print_line (debug (sequence [Some 1, Some 2])) term
        terminal.print_line (debug (sequence [Ok 1, Err "x", Ok 3, Err "y"])) term
        terminal.print_line (debug (add (Some 1) (Some 2))) term
        terminal.print_line (debug (add [1, 2] (pure 10))) term
        terminal.print_line (debug (traverse (\x -> Box (x * 3)) [1, 2, 3]).value) term
        doubled <- traverse (\n -> say n term) [1, 2, 3]
        terminal.print_line (debug doubled) term
        r <- (traverse (\n -> say_ok n term) [4, -5, 6]).run
        terminal.print_line (debug r) term
        pure Success
