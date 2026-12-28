module free_type

# A type nothing in a lemma's statement fixes (the error type of
# `\v -> Ok v`) may be any type: a `have` gives the fact at every type at
# which the goal and the other facts make the same calls.

import std.collection.array
import std.collection.list
import std.string (debug)

lemma by_have vs : vs~List Int
    ensures len (list.map (\v -> Ok v) vs) == len vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have by_have rest

lemma at_bool vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have by_have vs

lemma at_two vs rs ss : vs~List Int, rs~List (Result Bool Int), ss~List (Result String Int), rs == list.map (\v -> Ok v) vs, ss == list.map (\v -> Ok v) vs
    ensures len rs == len ss
    proof
        have by_have vs

lemma at_a_parameter vs rs : vs~List Int, rs~List (Result (List e) Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have by_have vs

lemma at_refined vs rs : vs~List Int, rs~List (Result Nat Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have by_have vs

# The goal's type is free too.
lemma at_free vs : vs~List Int
    ensures len (list.map (\v -> Ok v) vs) + 1 == len vs + 1
    proof
        have by_have vs

# Nothing is free in the lemma, only in what it is given.
lemma by_argument vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have list.len_map (\v -> Ok v) vs

# A fact the `have` proves itself.
lemma by_fact v r : v~Int, r~Result Bool Int, r == Ok v
    ensures fmap (\x -> x + 1) r == Ok (v + 1)
    proof
        have fmap (\x -> x + 1) (Ok v) == Ok (v + 1)

# Two free types.
lemma two_free vs ws : vs~List Int, ws~List Int
    ensures len (list.map (\v -> Ok v) vs) + len (list.map (\w -> Err w) ws) == len vs + len ws
    proof
        have list.len_map (\v -> Ok v) vs
        have list.len_map (\w -> Err w) ws

lemma by_two_free vs ws rs ss : vs~List Int, ws~List Int, rs~List (Result Bool Int), ss~List (Result Int String), rs == list.map (\v -> Ok v) vs, ss == list.map (\w -> Err w) ws
    ensures len rs + len ss == len vs + len ws
    proof
        have two_free vs ws

# Only one of its two free types is needed.
lemma both vs ws : vs~List Int, ws~List Int
    ensures len (list.map (\v -> Ok v) vs) == len vs and len (list.map (\w -> Err w) ws) == len ws
    proof
        have list.len_map (\v -> Ok v) vs
        have list.len_map (\w -> Err w) ws

lemma by_one vs ws rs : vs~List Int, ws~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have both vs ws

# Each fact gives the next its type.
lemma first vs : vs~List Int
    ensures len (list.map (\v -> Ok v) vs) == len (list.map (\v -> Some (Ok v)) vs)
    proof
        have list.len_map (\v -> Ok v) vs
        have list.len_map (\v -> Some (Ok v)) vs

lemma second vs : vs~List Int
    ensures len (list.map (\v -> Some (Ok v)) vs) == len vs
    proof
        have list.len_map (\v -> Some (Ok v)) vs

lemma chain vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have first vs
        have second vs

# A precondition about the free type: proved where the `have` is, for any type.
lemma longer vs k : vs~List Int, k~Int, k >= len (list.map (\v -> Ok v) vs)
    ensures k >= len vs
    proof
        have list.len_map (\v -> Ok v) vs

lemma by_longer vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs >= len vs
    proof
        have list.len_map (\v -> Ok v) vs
        have longer vs (len rs)

# Needed at a type only its own fact at another gives: a second `have`.
# Fixes `b`'s type by `a`'s.
fn tie a b -> r : a~List (Result e Int), b~List (Result (List e) Int), r~Bool
    True

lemma nest vs : vs~List Int
    let a = list.map (\v -> Ok v) vs
    let b = list.map (\v -> Ok v) vs
    ensures len a == len b and tie a b
    proof
        have list.len_map (\v -> Ok v) vs

lemma two vs rs ss : vs~List Int, rs~List (Result Bool Int), ss~List (Result (List (List (List Bool))) Int), rs == list.map (\v -> Ok v) vs, ss == list.map (\v -> Ok v) vs
    ensures len rs == len ss
    proof
        have nest vs
        have nest vs

# Decided by running it, with an answer that is every type's.
lemma none_shown
    ensures debug (list.map (\x -> x) []) == "[]"

lemma by_none_shown xs : xs~List Bytes, xs == list.map (\x -> x) []
    ensures debug xs == "[]"
    proof
        have none_shown

# Running these shows or measures a value by a type nothing fixes, so they
# are proved, as they hold whatever it is.
lemma same_shown
    let xs = array.concat []
    ensures debug xs == debug xs

lemma same_size
    ensures size (array.concat []) == size (array.concat [])

# One with a proof is proved by it.
lemma with_proof
    ensures len (array.concat []) == 0
    proof
        have none_shown

# Its type written, it is run.
lemma shown_at_int
    ensures debug (the (Array Int) (array.concat [])) == "[]"
