module tree

# A fork/join tree summing 1..1024: every leaf is a `fork`, every inner
# node a `fork` that joins its two halves. The result does not depend on which
# worker runs what.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown (Sched)
import std.future
import std.future (Future)
import std.terminal
import std.terminal (Term)
import std.string (debug)

fn sum lo n sched -> f : lo~Nat, n~Nat, sched~Sched, f~Io (Future Nat)
    decreasing n
    if n <= 1
        do
            r <- future.fork sched (pure (lo * n))
            pure r
    else
        do
            let h = n / 2
            l <- sum lo h sched
            r <- sum (lo + h) (n - h) sched
            future.fork sched $ do
                (x, y) <- future.join (l, r)
                pure (x + y)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        f <- sum 1 1024 sched
        s <- future.join f
        terminal.print_line ("sum " ++ debug s) term
        pure Success
