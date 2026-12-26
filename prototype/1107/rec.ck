module rec

import std.collection.array

# Fills from `i` on; the recursive call's own `forall` is what proves it.
fn fill xs i x -> r : xs~Array Int, i~Nat, i <= len xs, x~Int, r~Array Int, len r == len xs,
                      forall j : j~Nat, j < len xs, r[j] == (if j < i then xs[j] else x)
    decreasing len xs - i
    if i < len xs then fill (array.set xs i x) (i + 1) x else xs

# By structure, over a list: at a value of any type.
fn drop_all y ys -> r : y~Int, ys~List Int, r~List Int, forall w : w~Int, contains r w == (contains ys w and w != y)
    match ys
        z :: rest -> if z == y then drop_all y rest else z :: drop_all y rest
        []        -> []

# Two variables.
fn table n -> f : n~Nat, f~Array Int, len f == n, forall i j : i~Nat, j~Nat, i < j, j < n, f[i] <= f[j]
    array.init n (\i -> 5)
lemma table_uses n : n~Nat, n > 8
    ensures (table n)[2] <= (table n)[7]
