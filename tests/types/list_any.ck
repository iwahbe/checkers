# `list.any` calls its predicate only with elements of the list, and is
# `list.all` negated, and the other way round.
module list_any

import std.collection.list

fn past xs n x -> r : xs~List Int, n~Int, x~Int, contains xs x, r~Bool
    x > n

fn some_past n xs -> r : n~Int, xs~List Int, r~Bool
    list.any (past xs n) xs

lemma not_all_below n xs : n~Int, xs~List Int, not (list.all (\x -> not (x > n)) xs)
    ensures list.any (\x -> x > n) xs
    proof
        have list.any_all (\x -> x > n) xs

lemma none_above n xs : n~Int, xs~List Int, not (list.any (\x -> not (x <= n)) xs)
    ensures list.all (\x -> x <= n) xs
    proof
        have list.all_any (\x -> x <= n) xs

lemma some_past_found
    ensures some_past 2 [1, 2, 3]
lemma some_past_none
    ensures not (some_past 3 [1, 2, 3])
lemma any_empty_false
    ensures not (list.any (\x -> x > 0) [])
