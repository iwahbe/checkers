# Deep non-tail recursion inside a behaviour (#607): each behaviour runs on a
# stack of its own, as deep as a worker's (#564, §13.8).
module deep_behaviour

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.list (map)
import std.future
import std.future (Future)
import std.string (debug)

fn upto n -> xs : n~Nat, xs~List Nat
    decreasing n
    match n
        0 -> []
        _ -> n :: upto (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, sched } = sys
        r <- future.fork sched (pure (len (map (+ 1) (upto 1000000))))
        n <- future.join r
        terminal.print_line (debug n) term
        pure Success
