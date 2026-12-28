module known_recursion

# In a development build (`ckc build`), recursion on a known value makes one
# copy, not one per step (SPEC §8.9): the copy for `n == 3` calls the
# general `down` with `2`. A release build unrolls it.

import std.system (System, ExitCode, Success)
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
