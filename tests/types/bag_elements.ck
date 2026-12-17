module bag_elements

import std.collection.bag

# A bag's values are values of its element type: a counterexample's bag
# holds values of the type only.

type Small = n~Int, n < 10

# Not every value of the type is there: a counterexample's are values of it.
lemma shown b x : b~bag.Bag Small, x~Small
    ensures bag.count x b == 0
