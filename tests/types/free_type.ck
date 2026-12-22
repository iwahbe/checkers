module free_type

# A type nothing in a lemma's statement fixes (the error type of
# `\v -> Ok v`) may be any type: a `have` gives the fact at every type at
# which the goal and the other facts make the same calls.

import std.collection.list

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
