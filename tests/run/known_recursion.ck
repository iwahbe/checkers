module known_recursion

# Recursion on a known value unrolls where its `decreasing` measure, computed
# from the known value, gets smaller (SPEC §8.9): one copy for each of `n ==
# 3`, 2, 1 and 0, and none calls the general `down`.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn down n x -> r : n~Nat, x~Int, r~Int
    decreasing n
    if n == 0 then x else down (n - 1) (x + n)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (down 3 (blackbox 10))) sys.term
        pure Success
