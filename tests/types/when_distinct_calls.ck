module when_distinct_calls

# A cown that a `do` block's line binds from a call's action differs from
# every cown in scope that the call can't reach: the rest of the block is
# built before the action runs.

import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.collection.list (unique)

fn exchange x y sched -> r : x~Cown Nat, y~Cown Nat, x != y, sched~Sched, r~Io Unit
    when a = x, b = y using sched
        pure (b, a)

fn same c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    exchange c c sched

fn fresh_pair sched -> r : sched~Sched, r~Io Unit
    do
        c <- cown.new 0 sched
        d <- cown.new 0 sched
        exchange c d sched

fn pick c sched -> r : c~Cown Nat, sched~Sched, r~Io (Cown Nat)
    pure c

fn make sched -> r : sched~Sched, r~Io (Cown Nat)
    cown.new 0 sched

fn both c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    do
        d <- make sched
        exchange c d sched
        e <- pick c sched
        exchange c e sched

# An action given as a value gives what its type says, and no more.
fn given act c sched -> r : act~Io (Cown Nat), c~Cown Nat, sched~Sched, r~Io Unit
    do
        d <- act
        exchange c d sched

# What a postcondition promises is known.
fn other c sched -> r : c~Cown Nat, sched~Sched, r~Io (d~Cown Nat, d != c)
    do
        d <- cown.new 0 sched
        pure d

fn promised c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    do
        d <- other c sched
        exchange c d sched

# Cowns inside a call's result are new too.
fn make_two sched -> r : sched~Sched, r~Io (Cown Nat, Cown Nat)
    do
        a <- cown.new 0 sched
        b <- cown.new 1 sched
        pure (a, b)

fn parts c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    do
        (d, e) <- make_two sched
        exchange c d sched
        exchange d e sched              # `make_two` may give one cown twice

# A list's elements: new cowns differ from all of them.
fn listed cs sched -> r : cs~List (Cown Nat), sched~Sched, r~Io Unit
    match cs
        x :: _ ->
            do
                d <- cown.new 0 sched
                exchange x d sched
        []     -> pure ()

fn outside d cs -> r : d~Cown Nat, cs~List (Cown Nat), not (contains cs d), r~Unit
    ()

fn not_listed cs sched -> r : cs~List (Cown Nat), sched~Sched, r~Io Unit
    do
        d <- cown.new 0 sched
        pure (outside d cs)

# Distinct elements, by the list's own condition.
fn first_two cs sched -> r : cs~List (Cown Nat), unique cs, sched~Sched, r~Io Unit
    match cs
        x :: y :: _ -> exchange x y sched
        _           -> pure ()
