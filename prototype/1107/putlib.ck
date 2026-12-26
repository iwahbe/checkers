module putlib

import std.collection.array

export fn put xs i x -> r : xs~Array Int, i~Nat, i < len xs, x~Int, r~Array Int, len r == len xs, r[i] == x, forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i x

# Every element is positive.
export fn positives n -> r : n~Nat, r~Array Int, len r == n, forall j : j~Nat, j < n, r[j] > 0
    array.repeat n 1
