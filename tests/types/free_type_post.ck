module free_type_post

# A type nothing in a function's postcondition fixes may be any type, as in
# a lemma's statement: a call gives the postcondition at every type at which
# the goal and the facts make the same calls.

import std.collection.list

fn count vs -> r : vs~List Int, r~Nat, r == len (list.map (\v -> Ok v) vs)
    match vs
        []        -> 0
        _ :: rest -> 1 + count rest

lemma at_bool vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == count vs
    proof
        auto

lemma at_two vs rs ss : vs~List Int, rs~List (Result Bool Int), ss~List (Result String Int), rs == list.map (\v -> Ok v) vs, ss == list.map (\v -> Ok v) vs
    ensures len rs == count vs and len ss == count vs
    proof
        auto

lemma at_a_parameter vs rs : vs~List Int, rs~List (Result (List e) Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == count vs
    proof
        auto

# A type parameter of the function, in a lambda of its postcondition.
fn count_at t vs -> r : t~ghost Type, vs~List Int, r~Nat, r == len (list.map (\v -> the (Result t Int) (Ok v)) vs)
    match vs
        []        -> 0
        _ :: rest -> 1 + count_at t rest

lemma by_parameter vs rs : vs~List Int, rs~List (Result Bool Int), rs == list.map (\v -> Ok v) vs
    ensures len rs == count_at Bool vs
    proof
        auto
