module take_until

# `take_until p xs` is the elements of `xs` before the first that satisfies
# `p`: all of them if none does.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn is_zero x -> r : x~Int, r~Bool
    x == 0

lemma take_until_stops_at_match
    ensures take_until is_zero [1, 2, 0, 3] == [1, 2]
lemma take_until_without_match
    ensures take_until is_zero [1, 2] == [1, 2]
lemma take_until_match_first
    ensures take_until is_zero [0, 1] == []
lemma take_until_string
    ensures take_until (\c -> c == c' ') "ab cd" == "ab"

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (take_until (\x -> x == n) [3, 2, n, 1])) term
        terminal.print_line (debug (take_until (\x -> x == n) [3, 2])) term
        terminal.print_line (debug (take_until (\c -> c == c'€') "ab€c")) term
        pure Success
