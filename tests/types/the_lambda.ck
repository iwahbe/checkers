module the_lambda

# `the t x` is `x`: a lambda is one function to the prover whether its type,
# or its result's, is written or not, so a fact about one is about the other.

import std.collection.list

lemma whole vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have list.len_map (the (Int -> Result Bool Int) (\v -> Ok v)) vs

lemma result vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have list.len_map (\v -> the (Result Bool Int) (Ok v)) vs

lemma over_local k vs rs : k~Int, vs~List Int, rs~List Int, rs == list.map (\v -> v + k) vs
    ensures len rs == len vs
    proof
        have list.len_map (the (Int -> Int) (\v -> v + k)) vs

# A type parameter of the lemma in the lambda's type, chosen at the `have`.
lemma generic e vs : e~ghost Type, vs~List Int
    ensures len (list.map (\v -> the (Result e Int) (Ok v)) vs) == len vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have generic e rest

lemma by_generic vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs
    proof
        have generic Bool vs

# Applied where it is written.
lemma applied n : n~Int
    ensures (the (Int -> Int) (\v -> v + 1)) n == n + 1
    proof
        auto

lemma applied_local f n : f~(Int -> Int), n~Int
    ensures (the (Int -> Int) f) n == f n
    proof
        auto

# Any function that gives back its parameter, and says no more of it.
fn same x -> r : x~a, r~a
    x

lemma by_same vs rs : vs~List Int, rs~List Int, rs == list.map (\v -> v + 1) vs
    ensures len rs == len vs
    proof
        have list.len_map (same (\v -> v + 1)) vs
