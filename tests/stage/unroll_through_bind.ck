module unroll_through_bind

# Recursion on known values through the copies of `Monad Io.bind` made for
# its known continuations unrolls (SPEC §8.9): a copy made for a known
# function, called with known values, runs its code in place, so `1`, `4`
# reach the calls of `sum` in it, whose copies unroll by `decreasing n`.

import std.system (System, ExitCode)
import std.io (Io)
import std.cown (Sched)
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
