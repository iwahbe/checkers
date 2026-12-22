module chain

# Behaviours that schedule behaviours: each behaviour on the actor's cown
# schedules the next one, 500 deep, and the last prints the trail, while 4
# more actors count in parallel. Behaviours on one cown run in the order
# scheduled, so the trail is the same every time.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.actor
import std.actor (Actor)
import std.terminal
import std.terminal (Term)
import std.cown (Sched)
import std.collection.list
import std.string (debug)

fn step term k a sched -> r : term~Term, k~Nat, a~Actor (List Nat), sched~Sched, r~Io Unit
    decreasing k
    when x = a.state using sched
        if k == 0
            trail term x
        else
            do
                step term (k - 1) a sched
                pure (k :: x)

fn add k n -> m : k~Nat, n~Nat, m~Nat
    n + k

fn count a k sched -> u : a~Actor Nat, k~Nat, sched~Sched, u~Io Unit
    decreasing k
    if k == 0
        pure ()
    else
        do
            actor.send a (add k) sched
            count a (k - 1) sched

fn report term name a sched -> r : term~Term, name~String, a~Actor s, sched~Sched, r~Io Unit
    when x = a.state using sched
        do
            terminal.print_line (name ++ " " ++ debug x) term
            pure x

fn first_three xs -> ys : xs~List Nat, ys~List Nat
    match xs
        a :: b :: c :: _ -> [a, b, c]
        _                -> xs

fn trail term xs -> ys : term~Term, xs~List Nat, ys~Io (List Nat)
    do
        terminal.print_line ("trail " ++ debug (len xs) ++ " " ++ debug (first_three xs)) term
        pure xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        t <- actor.new [] sched
        step term 500 t sched
        c1 <- actor.new 0 sched
        c2 <- actor.new 0 sched
        count c1 300 sched
        count c2 300 sched
        report term "c1" c1 sched
        report term "c2" c2 sched
        pure Success
