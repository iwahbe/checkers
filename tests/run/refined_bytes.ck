module refined_bytes

# An array of a refinement whose predicate isn't a constant bound is stored
# a word per element, and passes for an `Array U8` where the predicate
# implies `U8`'s: read as `Bytes`, it is read by its header. Indexing it,
# in a loop too, showing it, and builtins taking `Bytes` give its elements.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string
import std.string (debug)
import std.terminal
import std.collection.array

type Half = n~Nat, n * 2 < 512

fn halves n x -> r : n~Nat, x~Half, r~Array Half
    array.repeat n x

fn first xs -> r : xs~Bytes, r~Nat
    if 0 < len xs then xs[0] else 0

fn sum_from xs i acc -> r : xs~Bytes, i~Nat, i <= len xs, acc~Nat, r~Nat
    decreasing len xs - i
    if i < len xs then sum_from xs (i + 1) (acc + xs[i]) else acc

fn show xs -> r : xs~Bytes, r~String
    debug xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = halves 3 200
        terminal.print_line (debug (first xs)) sys.term
        terminal.print_line (debug (sum_from xs 0 0)) sys.term
        terminal.print_line (show xs) sys.term
        terminal.print_line (debug (string.from_utf8 (halves 2 104))) sys.term
        terminal.write_bytes (halves 2 33) sys.term
        terminal.print_line "" sys.term
        pure Success
