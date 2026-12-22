# A sleeping behaviour doesn't hold its thread: four behaviours each sleep
# for a second. Run on one thread, they finish together, about a second
# after they start, not four seconds, as they would one after another.
module sleepers

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.future
import std.time (now, since, sleep, secs)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, clock, sched } = sys
    do
        start <- now clock
        a <- future.fork sched (sleep clock (secs 1))
        b <- future.fork sched (sleep clock (secs 1))
        c <- future.fork sched (sleep clock (secs 1))
        d <- future.fork sched (sleep clock (secs 1))
        future.join (a, b, c, d)
        later <- now clock
        let took = since later start
        terminal.print_line (if took < secs 1 then "woke early" else if took < secs 4 then "awake" else "slept in turn") term
        pure Success
