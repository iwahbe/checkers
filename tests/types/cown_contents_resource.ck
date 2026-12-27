module cown_contents_resource

import std.actor
import std.cown
import std.cown (Cown, Sched)
import std.files (File)
import std.io (Io)

# E0405: each `when` could put a file in its cown.
fn one f c sched -> r : f~File, c~Cown (List File), sched~Sched, r~Io ()
    when old = c using sched
        pure (f :: old)

fn two f n c sched -> r : f~File, n~Cown Nat, c~Cown (List File), sched~Sched, r~Io ()
    when count = n, old = c using sched
        pure (count + 1, f :: old)

fn nested f n c sched -> r : f~File, n~Cown Nat, c~Cown (List File), sched~Sched, r~Io ()
    when count = n using sched
        do
            when old = c using sched
                pure (f :: old)
            pure (count + 1)

# E0405: made without one, at a type that is one.
fn empty sched -> r : sched~Sched, r~Io (Cown (Option File))
    cown.new None sched

fn idle sched -> r : sched~Sched, r~Io (actor.Actor (Option File))
    actor.new None sched

# E0405: `a` may be one.
fn generic x c sched -> r : x~own a, c~Cown (List a), sched~Sched, r~Io ()
    when old = c using sched
        pure (x :: old)

# Fine: an action gives a file only when it runs, and `a` here is none.
fn actions c sched -> r : c~Cown (Io File), sched~Sched, r~Io ()
    when act = c using sched
        pure act

fn plain x c sched -> r : x~a, c~Cown (List a), sched~Sched, r~Io ()
    when old = c using sched
        pure (x :: old)
