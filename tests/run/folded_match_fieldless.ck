module folded_match_fieldless

# A `match` on a constructor without fields written in the program is its
# arm, as one on a computed value is: `pick True n` is `n + 1`, as
# `pick (1 < 2) n` is. So is a copy made for such an argument: `walk n A`'s
# copy is `n`, `walk n (B 7)`'s is `n + 7`. Each `n` is the number of
# arguments, so only the arms are left to run, and the check that nothing
# known is left (`CHECKERS_RESIDUAL_CHECK=1`) finds no `match`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn pick flag n -> r : flag~Bool, n~Int, r~Int
    if flag then n + 1 else n - 1

enum E
    A
    B x : x~Int

fn walk n e -> r : n~Nat, e~E, r~Int
    decreasing n
    if n > 0 then walk (n - 1) e + 1 else match e
        A   -> 0
        B x -> x

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (pick True (len args))) sys.term
        terminal.print_line (debug (pick (1 < 2) (len args))) sys.term
        terminal.print_line (debug (walk (len args) A)) sys.term
        terminal.print_line (debug (walk (len args) (B 7))) sys.term
        pure Success
