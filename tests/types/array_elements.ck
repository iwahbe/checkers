# Which elements `repeat`, `init` and `reverse` give, from their lemmas.
module array_elements

import std.collection.array

lemma repeated n x k : n~Nat, x~Int, k~Nat, k < n
    ensures (array.repeat n x)[k] == x
    proof
        have array.repeat_at n x k

lemma squares n k : n~Nat, k~Nat, k < n
    ensures (array.init n (\i -> i * i))[k] == k * k
    proof
        have array.init_at n (\i -> i * i) k

lemma reversed xs : xs~Array Int, len xs > 0
    ensures (array.reverse xs)[0] == xs[len xs - 1]
    proof
        have array.reverse_at xs 0
