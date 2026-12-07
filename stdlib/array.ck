# array.ck — functions on arrays. `Array a` is in the prelude, with
# `len`, indexing (`xs[i]`), `++` and `==`; arrays of fixed-width numbers
# are packed.
module std.array

import std.list

# The list's elements, in order.
export fn from_list xs -> r : xs~List a, r~Array a, len r == list.length xs
    __builtin

# `n` copies of `x`.
export fn repeat n x -> r : n~Nat, x~a, r~Array a, len r == n
    __builtin

# `xs` with element `i` replaced by `x`; every other element is `xs`'s,
# which the prover knows without a lemma. When nothing else refers to `xs`,
# it is updated in place; otherwise this copies it.
export fn set xs i x -> r : xs~Array a, i~Nat, i < len xs, x~a, r~Array a, len r == len xs, r[i] == x
    __builtin

# The elements from `i` up to (not including) `j`.
export fn slice xs i j -> r : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, r~Array a, len r == j - i
    __builtin

# The arrays one after another, in time linear in the result.
export fn concat parts -> r : parts~List (Array a), r~Array a
    __builtin

# The elements in reverse order.
export fn reverse xs -> r : xs~Array a, r~Array a, len r == len xs
    __builtin

# `f` applied to each element, in order, written straight into the new
# array.
export fn map f xs -> r : f~(a -> b), xs~Array a, r~Array b, len r == len xs
    __builtin

# An array of `n` elements, element `i` being `f i`. `f` is called only
# with `i < n`, so it may index arrays of length `n` unchecked.
export fn init n f -> r : n~Nat, f~(i~Nat -> a, i < n), r~Array a, len r == n
    __builtin

# Whether `p` holds for every element (`True` for an empty array).
export fn all p xs -> r : p~(a -> Bool), xs~Array a, r~Bool
    all_from p xs 0

fn all_from p xs i -> r : p~(a -> Bool), xs~Array a, i~Nat, i <= len xs, r~Bool
    decreasing len xs - i
    if i < len xs then p xs[i] and all_from p xs (i + 1) else True

# Whether `x` is an element of `xs`.
export fn contains xs x -> r : xs~Array a, x~a, r~Bool
    contains_from xs x 0

fn contains_from xs x i -> r : xs~Array a, x~a, i~Nat, i <= len xs, r~Bool
    decreasing len xs - i
    if i < len xs then xs[i] == x or contains_from xs x (i + 1) else False

# How many times `x` occurs in `xs`.
export fn count x xs -> n : x~a, xs~Array a, n~Nat
    count_from x xs 0

fn count_from x xs i -> n : x~a, xs~Array a, i~Nat, i <= len xs, n~Nat
    decreasing len xs - i
    if i < len xs then (if xs[i] == x then 1 else 0) + count_from x xs (i + 1) else 0

# The first `n` elements, or all of `xs` if it is shorter.
export fn take n xs -> r : n~Nat, xs~Array a, r~Array a, len r <= len xs, n <= len xs implies len r == n
    slice xs 0 (if n <= len xs then n else len xs)

# All but the first `n` elements; empty if `xs` is shorter.
export fn drop n xs -> r : n~Nat, xs~Array a, r~Array a, len r <= len xs,
                           n <= len xs implies len r + n == len xs
    let k = if n <= len xs then n else len xs
    slice xs k (len xs)

# Element `i` of an array made from `x :: xs`: first `x`, then the elements
# of the array made from `xs`. Element `n` of any list's array follows by
# induction on the list.
export lemma from_list_cons x xs i : x~a, xs~List a, i~Nat, i <= list.length xs
    ensures (from_list (x :: xs))[i] == (if i == 0 then x else (from_list xs)[i - 1])
    proof
        __builtin

# The signatures above give only lengths; these axioms say which elements
# `slice`, `concat` and `map` give.

# Element `k` of a slice is element `i + k` of the source.
export lemma slice_at xs i j k : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, k~Nat, k < j - i
    ensures (slice xs i j)[k] == xs[i + k]
    proof
        __builtin

# Element `k` of `map f xs` is `f` of element `k` of `xs`.
export lemma map_at f xs k : f~(a -> b), xs~Array a, k~Nat, k < len xs
    ensures (map f xs)[k] == f xs[k]
    proof
        __builtin

# Slicing out the middle of three arrays gives the middle one.
export lemma slice_append pre mid post : pre~Array a, mid~Array a, post~Array a
    ensures slice (pre ++ mid ++ post) (len pre) (len pre + len mid) == mid
    proof
        __builtin

# No parts make an empty array: appending it to `xs` changes nothing. (`xs`
# gives the elements' type, which `concat []` alone doesn't.)
export lemma concat_nil xs : xs~Array a
    ensures xs ++ concat [] == xs
    proof
        __builtin

# The parts joined are the first part, then the rest joined.
export lemma concat_cons x xs : x~Array a, xs~List (Array a)
    ensures concat (x :: xs) == x ++ concat xs
    proof
        __builtin

# `x :: rest` on a non-empty array: `x` is its first element and `rest`
# the slice after it.
export lemma uncons_slice xs : xs~Array a, len xs > 0
    ensures Seq.uncons xs == Some (xs[0], slice xs 1 (len xs))
    proof
        __builtin

# Two arrays are equal when their lengths are and so are their elements.
export lemma ext xs ys : xs~Array a, ys~Array a, len xs == len ys,
                         same: forall k : k~Nat, k < len xs, xs[k] == ys[k]
    ensures xs == ys

# Element `m` of two slices side by side is element `m` of the slice
# spanning both.
lemma join_at xs i j k : xs~Array a, i~Nat, j~Nat, k~Nat, i <= j, j <= k, k <= len xs
    ensures forall m : m~Nat, m < k - i, (slice xs i j ++ slice xs j k)[m] == (slice xs i k)[m]
    proof
        have slice_at xs i k m
        if m < j - i
            have slice_at xs i j m
        else
            have slice_at xs j k (m - (j - i))
            have len (slice xs i j) == j - i

# Two slices side by side make the slice spanning both.
export lemma slice_join xs i j k : xs~Array a, i~Nat, j~Nat, k~Nat, i <= j, j <= k, k <= len xs
    ensures slice xs i j ++ slice xs j k == slice xs i k
    proof
        have join_at xs i j k

# All but the first element of a list's array is the array of its tail.
lemma from_list_rest x xs : x~a, xs~List a
    ensures slice (from_list (x :: xs)) 1 (list.length xs + 1) == from_list xs
    proof
        have from_list_rest_at x xs

# Element by element, which proves the arrays equal.
lemma from_list_rest_at x xs : x~a, xs~List a
    ensures forall k : k~Nat, k < list.length xs, (slice (from_list (x :: xs)) 1 (list.length xs + 1))[k] == (from_list xs)[k]
    proof
        have slice_at (from_list (x :: xs)) 1 (list.length xs + 1) k
        have from_list_cons x xs (k + 1)

# A list made into an array and back is the same list.
export lemma from_list_from xs : xs~List a
    ensures list.from (from_list xs) == xs
    proof
        match xs
            []        -> auto
            x :: rest ->
                have from_list_rest x rest
                have uncons_slice (from_list xs)
                have from_list_cons x rest 0
                have from_list_from rest

# An array made into a list and back is the same array.
export lemma from_from xs : xs~Array a
    ensures from_list (list.from xs) == xs
    proof
        have from_from_all xs

# Element by element, which proves the arrays equal.
lemma from_from_all xs : xs~Array a
    ensures forall k : k~Nat, k < len xs, (from_list (list.from xs))[k] == xs[k]
    proof
        have from_from_at xs k

# Element `k`, by induction on the array: element `k - 1` of the rest.
lemma from_from_at xs k : xs~Array a, k~Nat, k < len xs
    ensures (from_list (list.from xs))[k] == xs[k]
    proof
        decreasing len xs
        let rest = slice xs 1 (len xs)
        have uncons_slice xs
        have from_list_cons xs[0] (list.from rest) k
        if k > 0
            have from_from_at rest (k - 1)
            have slice_at xs 1 (len xs) (k - 1)
        else
            auto

# `map` is `list.map` on the elements.
export lemma from_map f xs : f~(a -> b), xs~Array a
    ensures list.from (map f xs) == list.map f (list.from xs)
    proof
        decreasing len xs
        if len xs > 0
            let rest = slice xs 1 (len xs)
            have uncons_slice xs
            have uncons_slice (map f xs)
            have map_at f xs 0
            have map_rest f xs
            have from_map f rest
            have list.from (map f xs) == f xs[0] :: list.from (map f rest)
        else
            auto

# `map f` of all but the first element is all but the first of `map f`.
lemma map_rest f xs : f~(a -> b), xs~Array a, len xs > 0
    ensures slice (map f xs) 1 (len xs) == map f (slice xs 1 (len xs))
    proof
        have map_rest_at f xs

# Element by element, which proves the arrays equal.
lemma map_rest_at f xs : f~(a -> b), xs~Array a, len xs > 0
    ensures forall k : k~Nat, k < len xs - 1, (slice (map f xs) 1 (len xs))[k] == (map f (slice xs 1 (len xs)))[k]
    proof
        have slice_at (map f xs) 1 (len xs) k
        have slice_at xs 1 (len xs) k
        have map_at f xs (k + 1)
        have map_at f (slice xs 1 (len xs)) k

instance Functor Array
    transparent fn fmap g xs
        map g xs
    lemma fmap_id xs
        proof
            have from_from (map (\x -> x) xs)
            have from_map (\x -> x) xs
            have list.map_id (list.from xs)
            have from_from xs
    lemma fmap_comp g h xs
        proof
            have from_from (map (\x -> g (h x)) xs)
            have from_from (map g (map h xs))
            have from_map (\x -> g (h x)) xs
            have from_map g (map h xs)
            have from_map h xs
            have list.map_comp g h (list.from xs)

# ── Sorting ──────────────────────────────────────────────────────────────────
# Stable, by the merge sort of `std.list`.

# `xs` in order (`Ord`).
export fn sort xs -> r : Ord a, xs~Array a, r~Array a, len r == len xs,
                         list.sorted (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort (list.from xs)
    have from_list_from s
    from_list s

# `xs` in the order of `key` of each element (`Ord`).
export fn sort_as key xs -> r : Ord k, key~(a -> k), xs~Array a, r~Array a, len r == len xs,
                                list.sorted_as key (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort_as key (list.from xs)
    have from_list_from s
    from_list s

# `xs` in the order `le` gives, which must put any two elements in order
# one way or the other (`total`).
export fn sort_by le xs -> r : le~(a -> a -> Bool), xs~Array a,
                               total: forall x y : x~a, y~a, le x y or le y x,
                               r~Array a, len r == len xs, list.sorted_by le (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort_by le (list.from xs)
    have from_list_from s
    from_list s

check list.from (from_list [3, 1, 2]) == [3, 1, 2]
check list.from (sort (from_list [3, 1, 2])) == [1, 2, 3]
check list.from (sort_by (\x y -> x >= y) (from_list [1, 3, 2])) == [3, 2, 1]
check len (repeat 4 7) == 4
check list.from (set (from_list [1, 2, 3]) 1 9) == [1, 9, 3]
check list.from (slice (from_list [1, 2, 3, 4]) 1 3) == [2, 3]
check list.from (concat [from_list [1, 2], from_list [], from_list [3]]) == [1, 2, 3]
check list.from (reverse (from_list [1, 2, 3])) == [3, 2, 1]
check list.from (map (\x -> x * 2) (from_list [1, 2, 3])) == [2, 4, 6]
check list.from (init 4 (\i -> i * i)) == [0, 1, 4, 9]
check len (init 0 (\i -> i)) == 0
check all (\x -> x > 0) (from_list [1, 2, 3]) and not (all (\x -> x > 1) (from_list [1, 2, 3]))
check contains (from_list [1, 2, 3]) 2 and not (contains (from_list [1, 2, 3]) 5)
check count 1 (from_list [1, 2, 1]) == 2
check list.from (take 2 (from_list [1, 2, 3])) == [1, 2] and list.from (take 5 (from_list [1])) == [1]
check list.from (drop 2 (from_list [1, 2, 3])) == [3] and list.from (drop 5 (from_list [1])) == []
check from_list [104, 105] == b"hi"
check list.from (slice (from_list [1, 2, 3] ++ from_list [4, 5] ++ from_list [6]) 3 5) == [4, 5]
check (slice (from_list [1, 2, 3, 4]) 1 3)[1] == (from_list [1, 2, 3, 4])[2]
check list.from (concat [from_list [1, 2], from_list [3]]) == list.from (from_list [1, 2] ++ concat [from_list [3]])
check list.from (from_list [1, 2] ++ concat []) == [1, 2]
check (from_list [7, 8, 9])[0] == 7 and (from_list [7, 8, 9])[2] == (from_list [8, 9])[1]
check (from_list [300, 70000])[1] == (from_list [70000])[0] and (from_list [-1, 2])[0] == -1
check (from_list ["a", "b", "c"])[0] == "a" and (from_list ["a", "b", "c"])[1] == (from_list ["b", "c"])[0]
