module bag_equality

import std.system (System, ExitCode)
import std.io (Io)
import std.string (debug)
import std.terminal (Term)
import std.bag
import std.collection.list
import std.collection.array
import std.hint (blackbox)

# A bag counts its elements by `==`: equal arrays stored differently (an
# `Array U8` used as an `Array Nat` is bytes, `array.from` at `Nat` words)
# are one element.
fn present xs ys -> n : xs~Array Nat, ys~Array Nat, xs == ys, n~Nat, n == 1
    bag.count xs (list.bag [ys])

fn words n -> r : n~Nat, r~Array Nat
    array.from [n, 2]

fn shown xs ys term -> r : xs~Array Nat, ys~Array Nat, xs == ys, term~Term, r~Io Unit
    do
        terminal.print_line (debug (present xs ys)) term
        terminal.print_line (debug (list.bag [xs, ys])) term

fn same xs ys term -> r : xs~Array Nat, ys~Array Nat, term~Term, r~Io Unit
    if xs == ys then shown xs ys term else pure ()

# Its elements are shown in order of their values.
export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        same (blackbox b"\x01\x02") (words (blackbox 1)) sys.term
        terminal.print_line (debug (list.bag [blackbox 10, 9, 10])) sys.term
        terminal.print_line (debug (bag.sum (list.bag [blackbox 10]) (list.bag [9]) == list.bag [9, 10])) sys.term
        pure Success
