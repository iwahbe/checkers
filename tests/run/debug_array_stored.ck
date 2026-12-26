module debug_array_stored

# An array's numbers are shown alike however it is stored (its elements' own
# type, a range that arithmetic gives, a word each) and at whichever type it
# is used.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.collection.array
import std.hint (blackbox)

type Half = n~Nat, n * 2 < 512
type Digit = n~Nat, n < 16

fn halves x -> r : x~Half, r~Array Half
    array.repeat 2 x

fn digit n -> r : n~Nat, r~Digit
    n % 16

fn as_bytes xs -> r : xs~Bytes, r~String
    debug xs

fn as_ints xs -> r : xs~Array Int, r~String
    debug xs

fn shown x -> r : x~a, r~String
    debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = blackbox 7
        let words = halves (blackbox 7)
        terminal.print_line (as_bytes words) sys.term
        terminal.print_line (as_ints words) sys.term
        terminal.print_line (as_bytes b"\x07\x07") sys.term
        terminal.print_line (shown (array.from [n % 16])) sys.term
        terminal.print_line (shown (array.from [digit n])) sys.term
        terminal.print_line (shown [Some (blackbox b"hi"), Some b""]) sys.term
        pure Success
