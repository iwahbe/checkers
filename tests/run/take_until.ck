module take_until

# `take_until p xs` is the elements of `xs` before the first that satisfies
# `p`: all of them if none does.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

check take_until (\x -> x == 0) [1, 2, 0, 3] == [1, 2]
check take_until (\x -> x == 0) [1, 2] == [1, 2]
check take_until (\x -> x == 0) [0, 1] == []
check take_until (\c -> c == c' ') "ab cd" == "ab"

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (take_until (\x -> x == n) [3, 2, n, 1])) term
        terminal.print_line (debug (take_until (\x -> x == n) [3, 2])) term
        terminal.print_line (debug (take_until (\c -> c == c'€') "ab€c")) term
        pure Success
