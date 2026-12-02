module par_join_stress

# A component of `par` joins a future not yet filled: it waits for it, on a
# thread of its own or not.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.future
import std.string (debug)

fn slow n -> r : n~Nat, r~Nat
    decreasing n
    if n < 2 then n else slow (n - 1) + slow (n - 2)

export fn main args sys -> code : args~List String, sys~System, code~Io ExitCode
    do
        later <- future.fork sys.sched (pure (slow 30))
        joined <- future.join later
        let (a, b) = par (joined, 1)
        terminal.print_line (debug (a + b)) sys.term
        pure Success
