module free_type_run

# Statements about a type nothing fixes that running measures values by:
# running decides nothing, so none is proved, and none is said to be false.

import std.collection.array

fn smaller x y -> r : x~a, y~a, r~Bool
    size x < size y

lemma by_array
    ensures smaller (array.concat []) (array.concat [])

lemma through_let
    let xs = array.concat []
    ensures smaller xs xs

lemma by_constructor
    ensures smaller (Some (array.concat [])) (Some (array.concat []))

lemma with_proof
    ensures smaller (array.concat []) (array.concat [])
    proof
        auto

lemma in_have n : n~Int
    ensures n == n
    proof
        have smaller (array.concat []) (array.concat [])

fn in_postcondition n -> r : n~Int, r~Bool, r == smaller (array.concat []) (array.concat [])
    True

type Refined = n~Int, smaller (array.concat []) (array.concat [])

fn in_refinement n -> r : n~Int, r~Refined
    n

fn needs n -> r : n~Int, smaller (array.concat []) (array.concat []), r~Int
    n

fn in_precondition n -> r : n~Int, r~Int
    needs n

# A `ghost` value nothing fixes.
record Held n : n~Int
    v~ghost Int, v == n

fn hold u -> h : u~Unit, h~Held n
    Held n

lemma by_value
    ensures (hold ()).v == 4

# False at every type.
lemma at_none
    ensures len (array.concat []) == 1

# What the one above would give, were it a lemma.
lemma at_bytes b : b~Bytes, b == array.concat []
    ensures smaller b b
    proof
        auto
