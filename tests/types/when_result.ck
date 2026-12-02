module when_result

import std.io (Io)
import std.cown (Cown, Sched)

export fn wrong c sched -> result : c~Cown Nat, sched~Sched, result~Io Nat
    when v = c using sched
        pure (v + 1)
