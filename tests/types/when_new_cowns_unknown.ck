module when_new_cowns_unknown

# A cown made by `cown.new` differs from every cown in scope, though what
# it holds is known only later, or never.

import std.io (Io)
import std.cown
import std.cown (Cown, Sched)

fn exchange x y sched -> r : x~Cown (List Nat), y~Cown (List Nat), x != y, sched~Sched, r~Io Unit
    when a = x, b = y using sched
        pure (b, a)

fn later sched -> r : sched~Sched, r~Io Unit
    do
        a <- cown.new [] sched
        b <- cown.new [] sched
        when x = a, y = b using sched
            pure (1 :: x, 2 :: y)

fn never sched -> r : sched~Sched, r~Io Unit
    do
        a <- cown.new None sched
        b <- cown.new None sched
        when x = a, y = b using sched
            pure (x, y)

fn by_call sched -> r : sched~Sched, r~Io Unit
    do
        a <- cown.new [] sched
        b <- cown.new [] sched
        exchange a b sched

fn given d sched -> r : d~Cown (Option Nat), sched~Sched, r~Io Unit
    do
        a <- cown.new None sched
        when x = a, y = d using sched
            pure (x, y)

# One unknown for both, which nothing fixes: a list holds them.
fn one_unknown sched -> r : sched~Sched, r~Io Int
    do
        a <- cown.new None sched
        b <- cown.new None sched
        when x = a, y = b using sched
            pure (x, y)
        pure (len [a, b])
