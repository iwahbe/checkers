module put

import std.collection.array

fn put xs i x -> r : xs~Array Int, i~Nat, i < len xs, x~Int, r~Array Int, len r == len xs, r[i] == x, forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i x

