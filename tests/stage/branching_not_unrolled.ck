module branching_not_unrolled

# A branching recursion isn't unrolled (SPEC §8.9): each step of `sum` makes
# two steps, so its copies would be as many as the calls the program makes.
# The calls from `main` get their copies (`sum 1 4 sched` reaches them
# through the copies of `Monad Io.bind` made for its continuations, run in
# place), and their steps call `sum` itself.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown (Sched)
import std.future
import std.future (Future)

fn sum lo n sched -> f : lo~Nat, n~Nat, sched~Sched, f~Io (Future Nat)
    decreasing n
    if n <= 1
        future.fork sched (pure (lo * n))
    else
        let h = n / 2
        do
            l <- sum lo h sched
            r <- sum (lo + h) (n - h) sched
            future.fork sched $ do
                (x, y) <- future.join (l, r)
                pure (x + y)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { sched } = sys
    do
        f <- sum 1 4 sched
        _ <- future.join f
        pure Success
