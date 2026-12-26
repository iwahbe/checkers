# Code between a recursive call and the `++`, `+` or `*` after it, which
# computes the other operand and can neither fail nor be seen, is computed
# before the call (§14), so the recursion is made tail recursion: ten
# million steps run in constant stack. Every result is the one the
# recursion gives, its pieces in its order.
module tailrec_moved

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.string
import std.string (debug)
import std.char

fn line s term : s~String, term~Term
    terminal.print_line s term

fn mark n -> s : n~Nat, s~String
    if n % 3 == 0 then "x" else "."

# The piece made after the call, from the argument.
fn marks n -> r : n~Nat, r~String
    if n == 0 then "" else marks (n - 1) ++ mark n

# The digits of `n` in base `b`, the last made after the call.
fn digits n b -> r : n~Nat, b~Nat, 2 <= b, b <= 10, r~String
    decreasing n
    if n < b then mark_digit n else digits (n / b) b ++ mark_digit (n % b)

fn mark_digit d -> s : d~Nat, d < 10, s~String
    string.from_char (char.from_ascii ('0' + d))

fn pairs n -> r : n~Nat, r~Bytes
    if n == 0 then b"" else pairs (n - 1) ++ (if n % 2 == 0 then b"ab" else b"c")

fn squares n -> r : n~Nat, r~Array Int
    if n == 0 then array.from [] else squares (n - 1) ++ array.from [n * n + (-300)]

fn names n -> r : n~Nat, r~Array String
    if n == 0 then array.from [] else names (n - 1) ++ array.from [mark n]

fn halves n -> r : n~Nat, r~List Nat
    if n == 0 then [] else halves (n - 1) ++ [n / 2, n % 2]

fn total n -> r : n~Nat, r~Nat
    if n == 0 then 0 else total (n - 1) + n * n

fn product n -> r : n~Nat, r~Nat
    if n == 0 then 1 else product (n - 1) * (n % 3 + 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        line (marks 7) term
        line (digits 1234567890123456789 10 ++ " " ++ digits 255 2) term
        line (digits 340282366920938463463374607431768211455 10) term
        line (debug (pairs 5)) term
        line (debug (list.from (squares 4))) term
        line (debug (list.from (names 4))) term
        line (debug (halves 4)) term
        line (debug (total 10) ++ " " ++ debug (product 6)) term
        let n = 10000000
        line (debug (len (marks n).bytes)) term
        line (debug (len (pairs n))) term
        line (debug (total n)) term
        pure Success
