module when_specification

# A `when` in a specification holds each cown once, as in a body.

import std.cown (Cown, Sched)
import std.io (Io)

fn zero act -> r : act~Io Unit, r~Int
    0

lemma twice c sched : c~Cown Nat, sched~Sched
    let act = when a = c, b = c using sched
        pure (a, b)
    ensures zero act == 0

lemma distinct c d sched : c~Cown Nat, d~Cown Nat, c != d, sched~Sched
    let act = when a = c, b = d using sched
        pure (a, b)
    ensures zero act == 0
