module when_last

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
