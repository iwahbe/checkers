module free_type_differs

# A type nothing fixes: what is known at one type, and what is not known
# at the type the goal is at.

import std.collection.array
import std.collection.list
import std.string (debug)

# A counterexample at the type it is given at.
lemma longer vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == len vs + 1
    proof
        have list.len_map (\v -> Ok v) vs

# No call here is of the lemma's function at a type its own could be.
lemma other_function vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.reverse (list.map (\v -> Ok v) vs)
    ensures len rs == len vs + 1
    proof
        have len (Some (Ok vs) :: []) == 1

# `debug` shows an empty `Array U8` as `b""`, any other as `[]`: running
# this says so of one type.
lemma shown
    ensures debug (array.concat []) == "[]"

lemma at_bytes b : b~Bytes, b == array.concat []
    ensures debug b == "[]"
    proof
        have shown

# A precondition about the free type is known at one type only.
lemma given vs n rs : vs~List Int, n~Int, rs~List (Result Bool Int), n == len (list.map (\v -> Ok v) vs), rs == list.map (\v -> Ok v) vs
    ensures len rs == n
    proof
        auto

# What a precondition says of its type is not so of every type.
lemma by_premise vs n rs : vs~List Int, n~Int, rs~List (Result Bool Int), n == len (list.map (\v -> Ok v) vs) + 1, rs == list.map (\v -> Ok v) vs
    ensures len rs + 1 == n
    proof
        have n == len (list.map (\v -> Ok v) vs) + 1

# Needed at a type only its own fact at another gives (`List Bool`): one
# `have` isn't given that one.
# Fixes `b`'s type by `a`'s.
fn tie a b -> r : a~List (Result e Int), b~List (Result (List e) Int), r~Bool
    True

lemma nest vs : vs~List Int
    let a = list.map (\v -> Ok v) vs
    let b = list.map (\v -> Ok v) vs
    ensures len a == len b and tie a b
    proof
        have list.len_map (\v -> Ok v) vs

lemma one vs rs ss : vs~List Int, rs~List (Result Bool Int), ss~List (Result (List (List (List Bool))) Int), rs == list.map (\v -> Ok v) vs, ss == list.map (\v -> Ok v) vs
    ensures len rs == len ss
    proof
        have nest vs
