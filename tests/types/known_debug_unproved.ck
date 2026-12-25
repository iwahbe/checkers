module known_debug_unproved

# A value known at compile time that shows a `Box` isn't computed: its
# instance isn't proved. One that shows an `Int` is.

import std.string (Debug, debug)

record Box
    value~Int

instance Debug Box
    fn debug x
        if 1 / x.value == 1 then "one" else "other"

let SHOWS_BOX = len (debug (Box 1))
let SHOWS_INT = len (debug 1)

# (Its parameter makes the prover decide it: a lemma without one is run.)
lemma box_known n : n~Nat
    ensures SHOWS_BOX == 3
    proof
        auto

lemma int_known n : n~Nat
    ensures SHOWS_INT == 1
    proof
        auto
