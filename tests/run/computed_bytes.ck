module computed_bytes

# An array whose element type is computed from a value is laid out where
# it is made as that type's layout is known there, and may be read as an
# `Array U8` where the type computes to `U8`: read by its header, whether
# the value is known when compiling or only when running.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.collection.array
import std.hint (blackbox)

fn pick b -> t : b~Bool, t~Type
    if b then U8 else Int

fn thrice b x -> r : b~Bool, x~pick b, r~Array (pick b)
    array.repeat 3 x

fn two_hundred b -> r : b~Bool, r~pick b
    match b
        True  -> 200
        False -> 200

fn first xs -> r : xs~Bytes, r~Nat
    if 0 < len xs then xs[0] else 0

fn sum_from xs i acc -> r : xs~Bytes, i~Nat, i <= len xs, acc~Nat, r~Nat
    decreasing len xs - i
    if i < len xs then sum_from xs (i + 1) (acc + xs[i]) else acc

fn sum xs -> r : xs~Bytes, r~Nat
    sum_from xs 0 0

fn by_value b xs -> r : b~Bool, xs~Array (pick b), r~Int
    match b
        True  -> first xs + sum xs
        False -> 0

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = thrice True 200
        terminal.print_line (debug xs) sys.term
        terminal.print_line (debug (first xs)) sys.term
        terminal.print_line (debug (sum xs)) sys.term
        let b = blackbox True
        terminal.print_line (debug (by_value b (thrice b (two_hundred b)))) sys.term
        pure Success
