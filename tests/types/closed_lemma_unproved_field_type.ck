module closed_lemma_unproved_field_type

# To show or measure a value whose field's type is computed from an earlier
# field, the runtime computes that type: a lemma that does isn't run where
# computing it isn't proved. What another field's type needs doesn't count.

import std.string (debug)

fn pick n -> t : n~Int, t~Type
    if 1 / n == 1 then List Int else Int

record ByFunction
    n~Int
    value~pick n

record Inline
    n~Int
    value~(if 1 / n == 1 then List Int else Int)

record Proved
    b~Bool
    value~(if b then List Int else Int)

record Other
    n~(n~Int, 1 / n > 0)
    b~Bool
    value~(if b then List Int else Int)

lemma shows_by_function
    ensures debug (ByFunction 1 [2]) == ""

lemma shows_inline
    ensures debug (Inline 1 [2]) == ""

lemma measures_inline
    ensures size (Inline 1 [2]) < size (Inline 1 [2])

lemma shows_proved
    ensures debug (Proved True [2]) == ""

lemma measures_proved
    ensures size (Proved True [2]) < size (Proved True [2])

lemma shows_other
    ensures debug (Other 1 True [2]) == ""
