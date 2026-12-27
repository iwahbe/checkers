# A `forall` promised that doesn't hold, and a caller asking more than one says.
module forall_post_false

import std.collection.array

fn above n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, f x == (x > n)
    \x -> x >= n

fn sets_two xs i -> r : xs~Array Int, i~Nat, i < len xs, r~Array Int, len r == len xs,
                        forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set (array.set xs 0 1) i 7

fn put xs i -> r : xs~Array Int, i~Nat, i < len xs, r~Array Int, len r == len xs,
                   forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i 7

fn asks_more xs -> r : xs~Array Int, len xs > 3, r~Array Int, len r == len xs, r[1] == 0
    put xs 3

class Clear t
    fn at x i -> r : x~t, i~Nat, r~Int

    fn clear x -> r : x~t, r~t, forall i : i~Nat, at r i == 0

record Ones
    left~Int

instance Clear Ones
    fn at x i -> r
        x.left

    fn clear x -> r
        Ones 1
