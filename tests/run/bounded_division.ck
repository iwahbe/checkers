module bounded_division

# Division and comparison where the bounds show the signs: `Nat`s divided
# by positive constants, past a word too, and an `Int` for contrast.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug, from_char)
import std.hint (blackbox)
import std.collection.list

# `n` in decimal, a digit at a time.
fn decimal n -> s : n~Nat, s~String
    decreasing n
    if n < 10 then from_char ('0' + n) else decimal (n / 10) ++ from_char ('0' + n % 10)

fn parts n -> r : n~Nat, r~(Nat, Nat, Bool, Bool)
    (n / 7, n % 7, n < 10, 10 < n)

fn signed n -> r : n~Int, r~(Int, Int, Bool)
    (n / 7, n % 7, n < 10)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let ns = blackbox [0, 9, 10, 4611686018427387903, 4611686018427387904, 18446744073709551621, 1000000000000000000000000000007]
        terminal.print_line (debug (list.map decimal ns)) term
        terminal.print_line (debug (list.map parts ns)) term
        terminal.print_line (debug (list.map signed (blackbox [-50, -4611686018427387905]))) term
        pure Success
