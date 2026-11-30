module when_same_cown_unknown

# A `when` holds each of its cowns once, though nothing in the program says
# what the cown holds: naming one cown twice, or by two names, is an error.

import std.cown (Cown, Sched)

fn twice sched -> r : sched~Sched, r~Unit
    let c = cown.new None sched
    when a = c, b = c using sched
        (a, b)
    ()

fn by_let sched -> r : sched~Sched, r~Unit
    let c = cown.new None sched
    let d = c
    when a = c, b = d using sched
        (a, b)
    ()
