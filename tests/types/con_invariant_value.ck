module con_invariant_value

import std.collection.list

# A constructor used as a function value, or applied to only some of its
# fields, owes its invariant wherever it may be called, as a function with
# a precondition does.
record Ordered
    lo~Int
    hi~Int, lo <= hi

fn by_let -> r : r~Ordered
    let mk = Ordered
    mk 5 1

fn by_partial xs -> r : xs~List Int, r~List Ordered
    list.map (Ordered 5) xs

fn by_partial_fine xs -> r : xs~List Nat, r~List Ordered
    list.map (Ordered 0) xs

fn apply f x -> r : f~(Int -> Ordered), x~Int, r~Ordered
    f x

fn by_param -> r : r~Ordered
    apply (Ordered 5) 1

fn by_return -> f : f~(Int -> Int -> Ordered)
    Ordered

enum Pair
    Mk lo hi : lo~Int, hi~Int, lo <= hi

fn by_enum xs -> r : xs~List Int, r~List Pair
    list.map (Mk 5) xs

# Every way of building an `Ordered` proves its invariant, so assuming it
# proves nothing false.
lemma ordered o : o~Ordered
    ensures o.lo <= o.hi
    proof
        auto

# (Its parameter makes the prover decide it: a lemma without one is run.)
lemma absurd n : n~Nat
    ensures False
    proof
        have ordered by_let
