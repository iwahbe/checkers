module q3t
import std.collection.array

test put_test xs -> r : xs~Array Int, 0 < len xs, r~Array Int, len r == len xs, forall j : j~Nat, 0 < j, j < len xs, r[j] == xs[j]
    array.set xs 0 7
