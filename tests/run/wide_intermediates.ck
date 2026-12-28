module wide_intermediates

# Integer operations whose intermediate values are past a word but within
# 128 bits by their bounds (§14): kept in registers, each result the same
# as on numbers of any size, below zero too, at the edges of the bounds.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (debug)
import std.hint (blackbox)

type Part = n~Nat, n < 2305843009213693951

type Signed = n~Int, -2305843009213693951 < n, n < 2305843009213693951

fn mulmod h -> r : h~Part, r~Part
    (h * 1609587929392839161 + 1442695040888963407) % 2305843009213693951

fn submod h -> r : h~Signed, r~Int
    (h * 1609587929392839161 - 1442695040888963407) % 2305843009213693951

fn negmod h -> r : h~Signed, r~Int
    -(h * 1609587929392839161) % 2305843009213693951

fn quot h -> r : h~Signed, r~Int
    h * 1609587929392839161 / 2305843009213693951

fn above h -> r : h~Signed, r~Bool
    h * 1609587929392839161 > 1442695040888963407 * 1000000000

fn twice h -> r : h~Part, r~Part
    let a = (h * 1609587929392839161 + 1442695040888963407) % 2305843009213693951
    (a * a) % 2305843009213693951

# Past a word, and its result too: a number of two words.
fn wide h -> r : h~Signed, r~Int
    h * 1609587929392839161 + 1

fn line s term : s~String, term~Term
    terminal.print_line s term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        # Given through `blackbox`, or the calls would be computed when compiling.
        line (debug (mulmod (blackbox 0), mulmod (blackbox 1), mulmod (blackbox 2305843009213693950))) term
        line (debug (submod (blackbox 0), submod (blackbox 1), submod (blackbox 2305843009213693950))) term
        line (debug (negmod (blackbox 0), negmod (blackbox (-1)), negmod (blackbox 2305843009213693950), negmod (blackbox (-2305843009213693950)))) term
        line (debug (quot (blackbox 1), quot (blackbox (-1)), quot (blackbox 2305843009213693950), quot (blackbox (-2305843009213693950)))) term
        line (debug (above (blackbox 896313282), above (blackbox 896313283), above (blackbox (-2305843009213693950)))) term
        line (debug (twice (blackbox 0), twice (blackbox 7), twice (blackbox 2305843009213693950))) term
        line (debug (wide (blackbox 2305843009213693950), wide (blackbox (-2305843009213693950)), wide (blackbox 1))) term
        pure Success
