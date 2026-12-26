module plain_product_tuple

# The values `plain_product` builds, as tuples: given the same memory.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn build n acc -> r : n~Nat, acc~List (Int, Int, Int), r~List (Int, Int, Int)
    if n == 0 then acc else build (n - 1) ((n, n + 1, n + 2) :: acc)

fn total xs -> r : xs~List (Int, Int, Int), r~Int
    match xs
        []              -> 0
        (a, b, c) :: ts -> a + b + c + total ts

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = build (blackbox 1000) []
        terminal.print_line (debug (total xs)) sys.term
        pure Success
