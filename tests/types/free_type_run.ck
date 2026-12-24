module free_type_run

# Statements about a type nothing fixes, whose answer depends on it: an
# empty `Array U8` shows as `b""`, any other as `[]`. None holds at every
# type, so none is proved, and none is said to be false at all of them.

import std.collection.array
import std.string (debug)

lemma at_most_types
    ensures debug (array.concat []) == "[]"

lemma at_bytes_only
    ensures debug (array.concat []) == "b\"\""

lemma through_let
    let xs = array.concat []
    ensures debug xs == "[]"

lemma by_constructor
    ensures debug (Some (array.concat [])) == "Some []"

lemma with_proof
    ensures debug (array.concat []) == "[]"
    proof
        auto

lemma in_have n : n~Int
    ensures n == n
    proof
        have debug (array.concat []) == "[]"

fn in_postcondition n -> r : n~Int, r~String, r == debug (array.concat [])
    "[]"

type Refined = n~Int, debug (array.concat []) == "[]"

fn in_refinement n -> r : n~Int, r~Refined
    n

fn needs n -> r : n~Int, debug (array.concat []) == "[]", r~Int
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
    ensures debug b == "[]"
    proof
        auto
