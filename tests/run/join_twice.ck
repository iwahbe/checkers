# A future joined twice gives both joins its value.
module join_twice

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.future
import std.future (Future)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, sched } = sys
        a <- future.fork sched (pure "shared")
        b <- future.fork sched $ do
            s <- future.join a
            pure (s ++ " once")
        c <- future.fork sched $ do
            s <- future.join a
            pure (s ++ " twice")
        (p, q) <- future.join (b, c)
        terminal.print_line p term
        terminal.print_line q term
        pure Success
