module bag_elements

import std.collection.bag

# A bag's values are values of its element type: a count of anything else
# is 0, and a counterexample's bag holds values of the type only.

lemma by_nat b x : b~bag.Bag Nat, x~Int
    ensures bag.count x b > 0 implies x >= 0

type Small = n~Int, n < 10

lemma by_alias b x : b~bag.Bag Small, x~Int
    ensures bag.count x b > 0 implies x < 10

record Range
    lo~Nat
    hi~Nat, lo <= hi

lemma by_invariant b lo hi : b~bag.Bag Range, lo~Nat, hi~Nat
    ensures hi < lo implies bag.count (Range lo hi) b == 0

record Holder
    b~bag.Bag Nat

lemma by_field h x : h~Holder, x~Int
    ensures bag.count x h.b > 0 implies x >= 0

lemma by_sum a b x : a~bag.Bag Nat, b~bag.Bag Nat, x~Int
    ensures bag.count x (bag.sum a b) > 0 implies x >= 0

# Not every value of the type is there: a counterexample's are values of it.
lemma shown b x : b~bag.Bag Small, x~Int
    ensures bag.count x b == 0
