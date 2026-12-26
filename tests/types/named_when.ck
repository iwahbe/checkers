# The cowns of a `when`, of the module's own functions.
module named_when

import std.io (Io)
import std.cown (Cown, Sched)

fn pick c -> r : c~Cown Int, r~Cown Int
    c

fn f c sched -> r : c~Cown Int, sched~Sched, r~Io Unit
    when a = pick c, b = pick c using sched
        pure (a, b)
