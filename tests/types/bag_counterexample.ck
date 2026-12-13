module bag_counterexample

import std.collection.bag

# A bag in a counterexample is shown as `debug` shows it: its values in
# order, each as many times as it is there.

record Holder
    b~bag.Bag Int

lemma whole b : b~bag.Bag Int
    ensures bag.count 1 b == 0

lemma inner h : h~Holder
    ensures bag.count 1 h.b == 0

lemma several b : b~bag.Bag Int
    ensures bag.count 2 b + bag.count 1 b <= 3

enum Color
    Red
    Green

lemma by_constructor b : b~bag.Bag Color
    ensures bag.count Green b == 0 or bag.count Red b == 0

# A count is never negative.
lemma counted b : b~bag.Bag Int
    ensures bag.count 1 b >= 0
