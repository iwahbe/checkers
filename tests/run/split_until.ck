module split_until

# `split_until p xs` is the elements of `xs` before the first that satisfies
# `p`, and the rest, from that element on: empty if none does.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn is_zero x -> r : x~Int, r~Bool
    x == 0

lemma split_until_at_match
    ensures split_until is_zero [1, 2, 0, 3] == ([1, 2], [0, 3])
lemma split_until_without_match
    ensures split_until is_zero [1, 2] == ([1, 2], [])
lemma split_until_match_first
    ensures split_until is_zero [0, 1] == ([], [0, 1])
lemma split_until_string
    ensures split_until (\c -> c == c' ') "ab cd" == ("ab", " cd")

# The elements before the first `n`, and whether there was one.
fn before n xs -> r : n~Int, xs~List Int, r~String
    match split_until (\x -> x == n) xs
        (front, [])     -> debug front ++ ", none"
        (front, x :: _) -> debug front ++ ", then " ++ debug x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (before n [3, 2, n, 1]) term
        terminal.print_line (before n [3, 2]) term
        terminal.print_line (debug (split_until (\c -> c == c'€') "ab€c")) term
        pure Success
