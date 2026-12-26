module loop
import std.collection.array

# reads its own result at another index: each read makes one more
fn count n -> r : n~Nat, r~Array Int, len r == n, forall j : j~Nat, 0 < j, j < n, r[j] == r[j - 1] + 1
    count_from (array.repeat n 0) 1

fn count_from xs i -> r : xs~Array Int, i~Nat, 1 <= i, r~Array Int, len r == len xs
    xs

lemma step n j : n~Nat, j~Nat, 3 <= j, j < n
    ensures (count n)[j] == (count n)[j - 2] + 2
    proof
        auto

# false, so the prover looks until nothing is left to do
lemma wrong n j : n~Nat, j~Nat, 3 <= j, j < n
    ensures (count n)[j] == (count n)[j - 2] + 3
    proof
        auto

# true, but by induction only
lemma far n j : n~Nat, j~Nat, j < n
    ensures (count n)[j] == (count n)[0] + j
    proof
        auto

# a named precondition's way of saying it, without the loop
fn sorted n -> r : n~Nat, r~Array Int, len r == n, forall i j : i~Nat, j~Nat, i < j, j < n, r[i] < r[j]
    array.repeat n 0

lemma step2 n j : n~Nat, j~Nat, 3 <= j, j < n
    ensures (sorted n)[j - 2] < (sorted n)[j]
    proof
        auto

lemma wrong2 n j : n~Nat, j~Nat, 3 <= j, j < n
    ensures (sorted n)[j - 2] > (sorted n)[j]
    proof
        auto
