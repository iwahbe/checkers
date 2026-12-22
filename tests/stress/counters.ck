module counters

# 4 counters, each bumped 200 times by separate behaviours; the final
# `when` holds all four, so it runs after every bump scheduled before it
# (causal order, #561). Every schedule prints the same total.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.terminal
import std.terminal (Term)
import std.string (debug)

fn bump c k sched -> u : c~Cown Nat, k~Nat, sched~Sched, u~Io Unit
    decreasing k
    if k == 0
        pure ()
    else
        do
            when n = c using sched
                pure (n + 1)
            bump c (k - 1) sched

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        a <- cown.new 0 sched
        b <- cown.new 0 sched
        c <- cown.new 0 sched
        d <- cown.new 0 sched
        bump a 200 sched
        bump b 200 sched
        bump c 200 sched
        bump d 200 sched
        when w = a, x = b, y = c, z = d using sched
            do
                terminal.print_line ("total " ++ debug (w + x + y + z)) term
                pure (w, x, y, z)
        pure Success
