module have_specification

# A `have` in a specification is proved, as in a body: else `wrong` and
# `use_wrong` would prove `False`.

fn some x -> r : x~Int, x >= 0, r~Option Nat
    Some x

fn natural x -> r : x~Nat, r~Bool, r
    x >= 0

lemma wrong n : n~Int
    ensures match n
        _ ->
            have n >= 0
            match some n
                Some m -> natural m
                None   -> True

lemma use_wrong x : x~Int
    ensures False
    proof
        have wrong (-1)

lemma right n : n~Int, n > 0
    ensures match n
        _ ->
            have n >= 0
            natural n
