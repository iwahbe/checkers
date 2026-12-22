module big_literals

# Number literals of any size: `Int` and `Nat` have no fixed size.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (debug)

fn pow b e -> r : b~Int, e~Nat, r~Int
    decreasing e
    match e
        0 -> 1
        _ -> b * pow b (e - 1)

# 2^127, one past the largest 128-bit signed integer.
fn value -> n : n~Int
    170141183460469231731687303715884105728

# Proved with the literal itself.
fn above -> n : n~Int, n > 170141183460469231731687303715884105727
    170141183460469231731687303715884105728

fn name n -> s : n~Int, s~String
    match n
        -170141183460469231731687303715884105729                      -> "below"
        170141183460469231731687303715884105728                       -> "2^127"
        1606938044258990275541962092341162602522202993782792835301376 -> "2^200"
        _                                                             -> "other"

lemma value_is_pow_127
    ensures value == pow 2 127
lemma hex_literal_value
    ensures 0x8000_0000_0000_0000_0000_0000_0000_0000 == value
lemma literal_is_pow_200
    ensures 1606938044258990275541962092341162602522202993782792835301376 == pow 2 200
lemma max_int128_plus_one
    ensures 170141183460469231731687303715884105727 + 1 == value
lemma min_int128_minus_one
    ensures -170141183460469231731687303715884105728 - 1 == -value - 1
lemma wide_product_divides
    ensures value * value / value == value

fn line s term : s~String, term~Term
    terminal.print_line s term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        line (debug value) term
        line (debug above) term
        line (debug (-170141183460469231731687303715884105728)) term
        line (debug 0x1_0000_0000_0000_0000_0000_0000_0000_0000) term
        line (name (pow 2 127)) term
        line (name (pow 2 200)) term
        line (name (-value - 1)) term
        line (name 3) term
        pure Success
