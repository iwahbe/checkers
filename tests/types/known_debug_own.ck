module known_debug_own

# A value known at compile time is shown by the type's own `Debug`, as when
# the program runs: the prover is given `[m]`, not the derived `[Meters 1]`.

import std.string (Debug, debug)

record Meters
    m~Int

instance Debug Meters
    fn debug x
        "m"

let SHOWN = debug [Meters 1]
let WIDTH = len SHOWN

check SHOWN == "[m]"
check WIDTH == 3

lemma shown_own
    ensures WIDTH == 3
    proof
        auto

lemma shown_derived
    ensures WIDTH == 10
    proof
        auto
