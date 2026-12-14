module when_unit

# A `when` is an action, `Io Unit`: it may be a function's result, or a
# branch's.

import std.io (Io)
import std.cown (Cown, Sched)

export fn bump c sched -> result : c~Cown Nat, sched~Sched, result~Io Unit
    when v = c using sched
        pure (v + 1)

export fn conditional c sched enabled -> result : c~Cown Nat, sched~Sched, enabled~Bool, result~Io Unit
    if enabled
        when v = c using sched
            pure (v + 1)
    else
        pure ()
