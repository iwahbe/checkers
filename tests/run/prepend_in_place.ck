# `a ++ b` where this is the last use of `b` but not of `a` (§14): a `b`
# no one else holds, with room, gets `a`'s elements in front of its own in
# place; a `b` someone else holds, a slice, or one of another layout is
# copied. Every result is the same.
module prepend_in_place

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.string (debug)

fn line s term : s~String, term~Term
    terminal.print_line s term

# A string with room after its bytes: built a piece at a time.
fn built n -> r : n~Nat, r~String
    if n == 0 then "" else built (n - 1) ++ "ab"

fn signed s -> r : s~String, r~String
    "-" ++ s

fn kept s -> r : s~String, r~(String, String)
    ("-" ++ s, s)

fn bytes_built n -> r : n~Nat, r~Bytes
    if n == 0 then b"" else bytes_built (n - 1) ++ b"xy"

fn words n -> r : n~Nat, r~Array String
    if n == 0 then array.from [] else words (n - 1) ++ array.from ["w"]

fn numbers n -> r : n~Nat, r~Array Int
    if n == 0 then array.from [] else numbers (n - 1) ++ array.from [7]

fn listed n -> r : n~Nat, r~List Nat
    if n == 0 then [] else listed (n - 1) ++ [n]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        line (signed (built 3)) term
        line (signed "") term
        let (a, b) = kept (built 2)
        line (a ++ " " ++ b) term
        line (debug (b"<" ++ bytes_built 3)) term
        line (debug (list.from (array.from ["a", "b"] ++ words 3))) term
        # Elements the right side's layout can't hold: a new array.
        line (debug (list.from (array.from [-1, 70000] ++ numbers 3))) term
        line (debug (list.from (array.from [1, 2] ++ numbers 3))) term
        line (debug ([0, 0] ++ listed 3)) term
        let long = built 1000
        line (debug (len (signed long).bytes)) term
        pure Success
