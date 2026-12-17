module array_set_frame

import std.collection.array

# `set` changes element `i` and no other.
fn set_first xs -> r : xs~Array Nat, len xs >= 2, r~Array Nat, len r == len xs, r[1] == xs[1]
    array.set xs 0 5

lemma other xs i x j : xs~Array Int, i~Nat, i < len xs, x~Int, j~Nat, j < len xs, j != i
    ensures (array.set xs i x)[j] == xs[j]

# Through two updates.
lemma twice xs i j k : xs~Array Int, i~Nat, j~Nat, k~Nat, i < len xs, j < len xs, k < len xs,
                       k != i, k != j
    ensures (array.set (array.set xs i 1) j 2)[k] == xs[k]

# Setting an element to itself changes nothing.
lemma same xs i : xs~Array Int, i~Nat, i < len xs
    ensures array.set xs i xs[i] == xs

# A property of every element holds after one is set to a value with it.
lemma keeps xs i x : xs~Array Int, i~Nat, i < len xs, x~Int, x >= 0,
                     every: forall k : k~Nat, k < len xs, xs[k] >= 0
    ensures forall k : k~Nat, k < len xs, (array.set xs i x)[k] >= 0
    proof
        have every k

# Element `j` may be the one set: E0450.
lemma any xs i x j : xs~Array Int, i~Nat, i < len xs, x~Int, j~Nat, j < len xs
    ensures (array.set xs i x)[j] == xs[j]
