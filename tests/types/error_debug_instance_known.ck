module error_debug_instance_known

# A value known at compile time that shows an `Int` is known, whatever is
# wrong with another type's `Debug` instance.

import std.string (Debug, debug)

record Box
    value~Int

instance Debug Box
    fn debug x
        1

let SHOWN = len (debug 1)

# (Its parameter makes the prover decide it: a lemma without one is run.)
lemma int_known n : n~Nat
    ensures SHOWN == 1
    proof
        auto
