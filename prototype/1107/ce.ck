module ce
import std.collection.array

fn put xs i x -> r : xs~Array Int, i~Nat, i < len xs, x~Int, r~Array Int, len r == len xs, r[i] == x,
                     forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    if i == 2 then array.set (array.set xs 0 1) i x else array.set xs i x

# a caller asking too much
fn user xs -> r : xs~Array Int, 3 < len xs, r~Array Int, r[1] == 0
    put xs 3 7

# one no trigger can be chosen for
fn big -> r : r~Nat, forall j : j~Nat, j < 3, r > j
    5
fn use_big -> r : r~Bool, r
    big > 2
