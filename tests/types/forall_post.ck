# A postcondition's `forall`: a caller has it at the values it reads the
# result at, with nothing written.
module forall_post

import std.collection.array

fn put xs i x -> r : xs~Array a, i~Nat, i < len xs, x~a, r~Array a, len r == len xs, r[i] == x,
                     forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i x

lemma reads xs : xs~Array Int, len xs > 5
    ensures (put xs 2 9)[4] == xs[4]

lemma by_let xs k : xs~Array Int, len xs > 5, k~Nat, k < len xs, k != 2
    let ys = put xs 2 9
    ensures ys[k] == xs[k]

lemma two_calls xs : xs~Array Int, len xs > 5
    ensures (put (put xs 2 9) 3 8)[4] == xs[4]

lemma by_equation xs ys : xs~Array Int, ys~Array Int, len xs > 5, ys == put xs 2 9
    ensures ys[4] == xs[4]

lemma from_argument xs ys : xs~Array Int, ys~Array Int, len xs > 5, len ys == len xs, put xs 2 9 == put ys 2 9
    ensures xs[4] == ys[4]

lemma same_elements xs : xs~Array Int, len xs > 5
    ensures put xs 2 xs[2] == xs

lemma under_forall xs : xs~Array Int, len xs > 5
    ensures forall k : k~Nat, k < len xs, k != 2, (put xs 2 9)[k] == xs[k]

fn fourth xs -> r : xs~Array Int, len xs > 5, r~Int
    (put xs 2 9)[4]

lemma unfolded xs : xs~Array Int, len xs > 5
    ensures fourth xs == xs[4]

# Its own recursive call's `forall` proves it.
fn fill xs i x -> r : xs~Array Int, i~Nat, i <= len xs, x~Int, r~Array Int, len r == len xs,
                      forall j : j~Nat, j < len xs, r[j] == (if j < i then xs[j] else x)
    decreasing len xs - i
    if i < len xs then fill (array.set xs i x) (i + 1) x else xs

# A call of the result.
fn without y xs -> r : y~Int, xs~List Int, r~List Int, forall z : z~Int, contains r z == (contains xs z and z != y)
    match xs
        x :: rest -> if x == y then without y rest else x :: without y rest
        []        -> []

lemma removed y xs : y~Int, xs~List Int
    ensures not (contains (without y xs) y)

# Two variables, in two reads, and one `forall` in another's conclusion.
fn zeros n -> r : n~Nat, r~Array Int, len r == n, forall i j : i~Nat, j~Nat, i < n, j < n, r[i] <= r[j]
    have two_zeros n
    array.repeat n 0

lemma two_zeros n : n~Nat
    ensures forall i j : i~Nat, j~Nat, i < n, j < n, (array.repeat n 0)[i] <= (array.repeat n 0)[j]
    proof
        have array.repeat_at n 0 i
        have array.repeat_at n 0 j

lemma ordered n : n~Nat, n > 8
    ensures (zeros n)[2] <= (zeros n)[7]

fn nested n -> r : n~Nat, r~Array Int, len r == n, forall i : i~Nat, i < n, forall j : j~Nat, j < n, r[i] <= r[j]
    zeros n

lemma equal n : n~Nat, n > 8
    ensures (nested n)[7] == (nested n)[2]

# One use leads to another.
fn count n -> r : n~Nat, r~Array Int, len r == n, forall j : j~Nat, 0 < j, j < n, r[j] == r[j - 1] + 1
    have counted n
    array.init n (\i -> i)

lemma counted n : n~Nat
    ensures forall j : j~Nat, 0 < j, j < n, (array.init n (\i -> i))[j] == (array.init n (\i -> i))[j - 1] + 1
    proof
        have array.init_at n (\i -> i) j
        have array.init_at n (\i -> i) (j - 1)

lemma two_steps n j : n~Nat, j~Nat, 3 <= j, j < n
    ensures (count n)[j] == (count n)[j - 2] + 2

# The result a function, and in a record's field.
fn above n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, f x == (x > n)
    \x -> x > n

lemma above_two
    ensures forall n : n~Int, above n (n + 1)

record Row
    cells~Array Int

fn row xs i -> r : xs~Array Int, i~Nat, i < len xs, r~Row, len r.cells == len xs,
                   forall j : j~Nat, j < len xs, j != i, r.cells[j] == xs[j]
    Row (array.set xs i 0)

lemma row_keeps xs : xs~Array Int, len xs > 5
    ensures (row xs 2).cells[4] == xs[4]

# Under a condition.
fn maybe b n -> r : b~Bool, n~Nat, r~Array Int, len r == n, b implies (forall j : j~Nat, j < n, r[j] == 0)
    have zero n
    array.repeat n 0

lemma zero n : n~Nat
    ensures forall j : j~Nat, j < n, (array.repeat n 0)[j] == 0
    proof
        have array.repeat_at n 0 j

lemma when_true n : n~Nat, n > 3
    ensures (maybe True n)[3] == 0

# A class's function: its instances prove it, a generic caller has it.
class Table t
    fn at x i -> r : x~t, i~Nat, r~Int

    fn clear x -> r : x~t, r~t, forall i : i~Nat, at r i == 0

record Zeros
    left~Int

instance Table Zeros
    fn at x i -> r
        x.left * i

    fn clear x -> r : forall i : i~Nat, at r i == 0
        Zeros 0

fn cleared x -> r : Table t, x~t, r~Int, r == 0
    at (clear x) 7

fn cleared_zeros -> r : r~Int, r == 0
    at (clear (Zeros 4)) 7
