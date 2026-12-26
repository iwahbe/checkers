# `/` and `%` of numbers past a word by a constant (§14): the 128-bit
# function for that divisor multiplies rather than divides, and gives the
# results division gives, Euclidean for every sign; by a divisor given when
# the program runs, the same.
module wide_division_constant

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn line s term : s~String, term~Term
    terminal.print_line s term

fn by_10 x -> s : x~Int, s~String
    debug (x / 10) ++ " " ++ debug (x % 10)

fn by_7 x -> s : x~Int, s~String
    debug (x / 7) ++ " " ++ debug (x % 7)

fn by_word x -> s : x~Int, s~String
    debug (x / 4294967295) ++ " " ++ debug (x % 4294967295) ++ " " ++ debug (x / 4294967296) ++ " " ++ debug (x % 4294967297)

fn by_large x -> s : x~Int, s~String
    debug (x / 4611686018427387903) ++ " " ++ debug (x % 4611686018427387903)

fn by_any x d -> s : x~Int, d~Int, d != 0, s~String
    debug (x / d) ++ " " ++ debug (x % d)

# An intermediate value past a word, its bounds within 128 bits.
fn scaled h -> r : h~Nat, h < 2305843009213693951, r~Int
    (h * 1000000007 + 12345) / 1000 % 1000000

fn all x -> s : x~Int, s~String
    by_10 x ++ " | " ++ by_any x (blackbox 10) ++ "\n" ++ by_7 x ++ " | " ++ by_any x (blackbox 7) ++ "\n" ++ by_word x ++ "\n" ++ by_large x ++ " | " ++ by_any x (blackbox 4611686018427387903)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        line (all (blackbox 340282366920938463463374607431768211455)) term
        line (all (blackbox (-170141183460469231731687303715884105728))) term
        line (all (blackbox 4611686018427387904)) term
        line (all (blackbox (-4611686018427387905))) term
        line (all (blackbox 98765432109876543210987654321)) term
        line (all (blackbox (-98765432109876543210987654321))) term
        line (debug (scaled (blackbox 2305843009213693950))) term
        pure Success
