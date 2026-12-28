# math.ck — order and integer arithmetic.
module std.math

import std.core (Int, Nat, Ord)
import std.collection.list (List)
import std.string (String)

# The smaller of `x` and `y` in their type's order: `x` if `x <= y`,
# else `y`.
export transparent fn min x y -> r : Ord a, x~a, y~a, r~a
    if x <= y then x else y

# The larger of `x` and `y` in their type's order: `x` if `x >= y`,
# else `y`.
export transparent fn max x y -> r : Ord a, x~a, y~a, r~a
    if x >= y then x else y

# `n` multiplied by itself `k` times: `pow n 0` is `1`, and
# `pow n (k + 1)` is `n * pow n k`. It is never negative for a base that
# isn't, and positive for a positive base, so `pow 10 k` is a `Nat` of at
# least 1.
export transparent fn pow n k -> r : n~Int, k~Nat, r~Int, n >= 0 implies r >= 0, n > 0 implies r > 0
    decreasing k
    if k == 0 then 1 else n * pow n (k - 1)

lemma min_smaller
    ensures min 3 5 == 3
lemma min_negative
    ensures min (-2) 7 == -2
lemma max_larger
    ensures max 3 5 == 5
lemma max_negatives
    ensures max (-2) (-7) == -2
lemma min_strings
    ensures min "b" "a" == "a"
lemma max_lists
    ensures max [1, 2] [1, 3] == [1, 3]
lemma pow_of_two
    ensures pow 2 10 == 1024
lemma pow_negative_base
    ensures pow (-3) 3 == -27
lemma pow_zero_zero
    ensures pow 0 0 == 1
lemma pow_beyond_64_bits
    ensures pow 2 100 == 1267650600228229401496703205376
