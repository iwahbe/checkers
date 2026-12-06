module bag_elements

import std.bag

# A bag's values are values of its element type: a count of anything else
# is 0, and a counterexample's bag holds values of the type only.

lemma by_nat b : b~bag.Bag Nat
    ensures bag.count (0 - 1) b == 0

type Small = n~Int, n < 10

lemma by_alias b x : b~bag.Bag Small, x~Int
    ensures bag.count x b > 0 implies x < 10

record Range
    lo~Nat
    hi~Nat, lo <= hi

lemma by_invariant b lo hi : b~bag.Bag Range, lo~Nat, hi~Nat
    ensures hi < lo implies bag.count (Range lo hi) b == 0

lemma by_part b x : b~bag.Bag (Bool, Nat), x~Int
    ensures x < 0 implies bag.count (True, x) b == 0

record Holder
    b~bag.Bag Nat

lemma by_field h : h~Holder
    ensures bag.count (0 - 1) h.b == 0

lemma by_sum a b : a~bag.Bag Nat, b~bag.Bag Nat
    ensures bag.count (0 - 1) (bag.sum a b) == 0

# Not every value of the type is there.
lemma shown b : b~bag.Bag Small
    ensures bag.count 3 b == 0
