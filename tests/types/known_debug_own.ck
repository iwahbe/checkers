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

lemma shown_by_own_debug
    ensures SHOWN == "[m]"
lemma width_of_shown
    ensures WIDTH == 3

# (Its parameter makes the prover decide it: a lemma without one is run.)
lemma shown_own n : n~Nat
    ensures WIDTH == 3
    proof
        auto

lemma shown_derived n : n~Nat
    ensures WIDTH == 10
    proof
        auto
