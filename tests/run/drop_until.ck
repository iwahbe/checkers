module drop_until

# `drop_until p xs` is what is left of `xs` from the first element that
# satisfies `p` on: empty if none does.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

check drop_until (\x -> x == 0) [1, 2, 0, 3] == [0, 3]
check drop_until (\x -> x == 0) [1, 2] == []
check drop_until (\x -> x == 0) [0, 1] == [0, 1]
check drop_until (\c -> c == c' ') "ab cd" == " cd"

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (drop_until (\x -> x == n) [3, 2, n, 1])) term
        terminal.print_line (debug (drop_until (\x -> x == n) [3, 2])) term
        terminal.print_line (debug (drop_until (\c -> c == c'€') "ab€c")) term
        pure Success
