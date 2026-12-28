module drop_until

# `drop_until p xs` is what is left of `xs` from the first element that
# satisfies `p` on: empty if none does.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

lemma drop_until_at_match
    ensures drop_until (\x -> x == 0) [1, 2, 0, 3] == [0, 3]
lemma drop_until_without_match
    ensures drop_until (\x -> x == 0) [1, 2] == []
lemma drop_until_first_matches
    ensures drop_until (\x -> x == 0) [0, 1] == [0, 1]
lemma drop_until_string
    ensures drop_until (\c -> c == c' ') "ab cd" == " cd"

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (drop_until (\x -> x == n) [3, 2, n, 1])) term
        terminal.print_line (debug (drop_until (\x -> x == n) [3, 2])) term
        terminal.print_line (debug (drop_until (\c -> c == c'€') "ab€c")) term
        pure Success
