# #673, #659, #662: `join` gives the values of a future or a tuple of futures,
# waiting (parked) until they are there.
module join_values

import std.future (Future)
import std.future
import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.string (debug)

fn sum xs -> n : xs~List Nat, n~Nat
    match xs
        []        -> 0
        x :: rest -> x + sum rest

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { sched, term } = sys
        a <- future.fork sched (pure (sum [1, 2, 3]))
        b <- future.fork sched (pure "six")
        let c = future.ready 15
        # `ts` is inferred: Then Nat (Then String (Last Nat)) (#659).
        (x, y, z) <- future.join (a, b, c)
        terminal.print_line (debug x ++ " is " ++ y) term
        w <- future.join a
        pure (if x + z == 21 and w == 6 then Success else Failure 1)
