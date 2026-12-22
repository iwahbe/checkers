module behaviours

# Benchmark (M16, §13.7): a fork/join tree of 65 536 behaviours that each add
# two numbers. Run with `--threads 1` and `--threads 2`; compare before and
# after a scheduler change.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown (Sched)
import std.future
import std.future (Future)
import std.terminal
import std.terminal (Term)
import std.string (format)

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
    let System { term, sched } = sys
    do
        f <- sum 1 65536 sched
        s <- future.join f
        terminal.print_line format"sum {s}" term
        pure Success
