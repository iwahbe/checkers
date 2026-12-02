module when_same_cown

# A `when` holds each of its cowns once: naming one cown twice is an error.

import std.io (Io)
import std.cown (Cown, Sched)

fn twice c sched -> r : c~Cown Nat, sched~Sched, r~Io Unit
    when a = c, b = c using sched
        pure (a + 1, b + 1)
