# What a call in a body promises with a `forall` is known where the function
# is called, and a value that breaks it is no counterexample.
module forall_post_body

import std.collection.array

fn swap xs i j -> r : xs~Array a, i~Nat, j~Nat, i < len xs, j < len xs, r~Array a
    array.set (array.set xs i xs[j]) j xs[i]

lemma swapped xs i j k : xs~Array a, i~Nat, j~Nat, k~Nat, i < len xs, j < len xs, k < len xs, k != i, k != j
    ensures (swap xs i j)[i] == xs[j] and (swap xs i j)[j] == xs[i] and (swap xs i j)[k] == xs[k]

fn keep xs -> r : xs~Array Int, len xs > 0, r~Array Int
    array.set xs 0 xs[0]

lemma wrong xs : xs~Array Int, len xs > 0
    ensures (keep xs)[0] >= 0
