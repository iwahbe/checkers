# array.ck — immutable arrays, and functions on them. `len xs` and `xs[i]`
# take constant time, and arrays of fixed-width numbers are packed; `Bytes`
# is an array of bytes.
module std.collection.array

import std.core (Bool, True, False, Eq, Functor, Nat, Option, Some, None, Ord, U8, antisym, not, refl, size, total, trans)
import std.seq (Build, Seq, all, contains, count, len)
import std.collection.list (List)
import std.collection.list

# An immutable array: `len xs` and `xs[i]` take constant time. Arrays of
# fixed-width numbers are packed; `std.collection.array` has its functions.
export abstract enum Array +a : a~Type

# A sequence of bytes, immutable: an array of `U8`, packed.
# `src[i]` is the byte at `i`.
export type Bytes = b~Array U8

# Arrays by their first elements where they differ; an array before any
# longer one that starts with it. `Bytes` are ordered by byte.
instance Ord (Array a) : Ord a
    transparent fn le xs ys
        array_le_from xs ys (array_mismatch xs ys)
    lemma trans xs ys zs
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys zs 0
            have array_le_skip xs zs 0
            have array_le_trans xs ys zs 0
    lemma total xs ys
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys xs 0
            have array_le_total xs ys 0
    lemma antisym xs ys
        proof
            have array_le_skip xs ys 0
            have array_le_skip ys xs 0
            have array_le_len xs ys 0
            have array_le_same xs ys 0

# Whether `xs` comes before `ys` or with it, comparing from index `i` on.
fn array_le_from xs ys i -> r : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, r~Bool
    decreasing len xs - i
    if len xs <= i
        True
    else if len ys <= i
        False
    else
        Ord.le xs[i] ys[i] and (not (Ord.le ys[i] xs[i]) or array_le_from xs ys (i + 1))

# The first index where two arrays differ, or the shorter one's length.
fn array_mismatch xs ys -> i : Eq a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                               (i < len xs and i < len ys) implies not (xs[i] == ys[i])
    array_mismatch_from xs ys 0

# `array_mismatch`, looking from index `i` on.
fn array_mismatch_from xs ys i -> r : Eq a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                                      r~Nat, i <= r, r <= len xs, r <= len ys,
                                      (r < len xs and r < len ys) implies not (xs[r] == ys[r])
    decreasing len xs - i
    if i < len xs and i < len ys and xs[i] == ys[i]
        array_mismatch_from xs ys (i + 1)
    else
        i

# Before the first index where they differ, two arrays are equal.
lemma array_mismatch_same xs ys k : xs~Array a, ys~Array a, k~Nat, k < array_mismatch xs ys
    ensures xs[k] == ys[k]
    proof
        have array_mismatch_from_same xs ys 0 k

lemma array_mismatch_from_same xs ys i k : xs~Array a, ys~Array a, i~Nat, i <= len xs,
                                           i <= len ys, k~Nat, i <= k,
                                           k < array_mismatch_from xs ys i
    ensures xs[k] == ys[k]
    proof
        decreasing len xs - i
        if i < len xs and i < len ys and xs[i] == ys[i] and i < k
            have array_mismatch_from_same xs ys (i + 1) k
        else
            auto

# Elements that are equal don't decide the order: comparing from `i` is
# comparing from where the arrays first differ.
lemma array_le_skip xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= array_mismatch xs ys
    ensures array_le_from xs ys i == array_le_from xs ys (array_mismatch xs ys)
    proof
        decreasing array_mismatch xs ys - i
        if i == array_mismatch xs ys
            auto
        else
            have array_mismatch_same xs ys i
            have refl xs[i]
            have array_le_skip xs ys (i + 1)

lemma array_le_trans xs ys zs i : Ord a, xs~Array a, ys~Array a, zs~Array a, i~Nat,
                                  i <= len xs, i <= len ys, array_le_from xs ys i, array_le_from ys zs i
    ensures array_le_from xs zs i
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i or len zs <= i
            auto
        else
            have Ord.trans xs[i] ys[i] zs[i]
            if Ord.le zs[i] xs[i]
                have Ord.trans ys[i] zs[i] xs[i]
                have Ord.trans zs[i] xs[i] ys[i]
                have array_le_trans xs ys zs (i + 1)
            else
                auto

lemma array_le_total xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs,
                               i <= len ys
    ensures array_le_from xs ys i or array_le_from ys xs i
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.total xs[i] ys[i]
            have array_le_total xs ys (i + 1)

lemma array_le_len xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                             array_le_from xs ys i, array_le_from ys xs i
    ensures len xs == len ys
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.antisym xs[i] ys[i]
            have array_le_len xs ys (i + 1)

lemma array_le_same xs ys i : Ord a, xs~Array a, ys~Array a, i~Nat, i <= len xs, i <= len ys,
                              array_le_from xs ys i, array_le_from ys xs i
    ensures forall k : k~Nat, i <= k, k < len xs, k < len ys, xs[k] == ys[k]
    proof
        decreasing len xs - i
        if len xs <= i or len ys <= i
            auto
        else
            have Ord.antisym xs[i] ys[i]
            if k == i
                auto
            else
                have array_le_same xs ys (i + 1) k

# The rest is a slice of the array: constant time; so is its length. So
# are its pieces.
instance Seq (Array a)
    type Elem = a
    type Piece = Array a
    # The class's promise, and that the rest is shorter.
    transparent fn uncons xs -> r : xs~Array a, r~Option (a, Array a),
                                    match r
                                        None           -> True
                                        Some (_, rest) -> size rest < size xs and builtin_len rest < builtin_len xs
        if builtin_len xs == 0 then None else Some (xs[0], array_rest xs)
    transparent fn len xs
        builtin_len xs
    transparent fn at_least n xs
        builtin_len xs >= n
    transparent fn split_at n xs
        (array_slice xs 0 n, array_slice xs n (builtin_len xs))
    # By index, from the first element.
    transparent fn contains xs x
        array_contains_from xs x 0
    lemma contains_uncons xs x
        proof
            if builtin_len xs == 0 then auto else have array_contains_rest xs x 0
    # By index, from the first element.
    transparent fn count xs x
        array_count_from xs x 0
    lemma count_uncons xs x
        proof
            if builtin_len xs == 0 then auto else have array_count_rest xs x 0

instance Build (Array a)
    transparent fn nil
        array_empty
    transparent fn cons x xs
        array_one x ++ xs

# The array of no elements.
fn array_empty -> r : r~Array a, len r == 0
    __builtin

# The array of `x` alone.
fn array_one x -> r : x~own a, r~Array a, len r == 1
    __builtin

# All but the first element: a slice sharing the array's storage.
fn array_rest xs -> r : xs~Array a, len xs > 0, r~Array a, len r + 1 == len xs, r == array_slice xs 1 (len xs)
    __builtin

# Whether `x` is among the elements of `xs` from index `i` on.
fn array_contains_from xs x i -> r : Eq a, xs~Array a, x~a, i~Nat, i <= builtin_len xs, r~Bool
    decreasing builtin_len xs - i
    if i < builtin_len xs then xs[i] == x or array_contains_from xs x (i + 1) else False

# How many elements of `xs` from index `i` on equal `x`: at most those.
fn array_count_from xs x i -> n : Eq a, xs~Array a, x~a, i~Nat, i <= builtin_len xs, n~Nat, n + i <= builtin_len xs
    decreasing builtin_len xs - i
    if i < builtin_len xs then (if xs[i] == x then 1 else 0) + array_count_from xs x (i + 1) else 0

# Looking in `xs` from `i + 1` on is looking in its rest from `i` on.
lemma array_contains_rest xs x i : Eq a, xs~Array a, x~a, i~Nat, i < builtin_len xs
    ensures array_contains_from xs x (i + 1) == array_contains_from (array_rest xs) x i
    proof
        decreasing builtin_len xs - i
        if i + 1 < builtin_len xs then have array_contains_rest xs x (i + 1) else auto

# Counting in `xs` from `i + 1` on is counting in its rest from `i` on.
lemma array_count_rest xs x i : Eq a, xs~Array a, x~a, i~Nat, i < builtin_len xs
    ensures array_count_from xs x (i + 1) == array_count_from (array_rest xs) x i
    proof
        decreasing builtin_len xs - i
        if i + 1 < builtin_len xs then have array_count_rest xs x (i + 1) else auto

# Elements `i` to `j` of `xs`, not `j`: a slice sharing its storage.
internal fn array_slice xs i j -> r : xs~Array a, i~Nat, j~Nat, i <= j, j <= builtin_len xs, r~Array a, builtin_len r == j - i
    __builtin

lemma array_rest_drops_first
    ensures array_rest b"abc" == b"bc"
lemma array_slice_middle
    ensures array_slice b"abc" 1 2 == b"b"

# The elements of any sequence (a list, an array, a string, a set), in
# order, as an array: `from [1, 2]`, `from "ab"`. Each is written in place
# into an array of the right length.
export fn from xs -> r : Seq s, xs~s, r~Array (Seq.Elem s), len r == Seq.len xs
    have Seq.len_uncons xs
    match xs
        x :: _ -> fill (repeat (Seq.len xs) x) 0 xs
        []     ->
            let e = concat []
            have concat_nil e
            e

# `r` with the elements of `xs` written from element `i` on.
fn fill r i xs -> q : Seq s, r~Array (Seq.Elem s), i~Nat, xs~s, i + Seq.len xs == len r,
                      q~Array (Seq.Elem s), len q == len r
    decreasing size xs
    have Seq.len_uncons xs
    match xs
        x :: rest -> fill (set r i x) (i + 1) rest
        []        -> r

# `n` copies of `x`.
export fn repeat n x -> r : n~Nat, x~a, r~Array a, len r == n
    __builtin

# `xs` with element `i` replaced by `x`; every other element is `xs`'s.
# When nothing else refers to `xs`, it is updated in place; otherwise this
# copies it.
export fn set xs i x -> r : xs~Array a, i~Nat, i < len xs, x~a, r~Array a, len r == len xs, r[i] == x,
                            forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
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
# array. `f` is called only with elements of `xs`, so it may assume
# `contains xs x`.
export fn map f xs -> r : f~(x~a -> b, contains xs x), xs~Array a, r~Array b, len r == len xs
    __builtin

# An array of `n` elements, element `i` being `f i`. `f` is called only
# with `i < n`, so it may index arrays of length `n` unchecked.
export fn init n f -> r : n~Nat, f~(i~Nat -> a, i < n), r~Array a, len r == n
    __builtin

# The signatures above give only lengths; these axioms say which elements
# `slice`, `concat`, `map`, `repeat`, `init` and `reverse` give.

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

# Element `k` of `repeat n x` is `x`.
export lemma repeat_at n x k : n~Nat, x~a, k~Nat, k < n
    ensures (repeat n x)[k] == x
    proof
        __builtin

# Element `k` of `init n f` is `f k`.
export lemma init_at n f k : n~Nat, f~(i~Nat -> a, i < n), k~Nat, k < n
    ensures (init n f)[k] == f k
    proof
        __builtin

# Element `k` of `reverse xs` is element `k` from the end of `xs`.
export lemma reverse_at xs k : xs~Array a, k~Nat, k < len xs
    ensures (reverse xs)[k] == xs[len xs - 1 - k]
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

# Element `k` of a list, for the proofs below.
fn at l k -> x : l~List a, k~Nat, k < len l, x~a
    match l
        y :: rest -> if k == 0 then y else at rest (k - 1)

# Element `k` of `fill r i xs`: `r`'s before `i`, then `xs`'s.
lemma fill_at r i xs k : Seq s, r~Array (Seq.Elem s), i~Nat, xs~s, i + Seq.len xs == len r, k~Nat, k < len r
    ensures (fill r i xs)[k] == (if k < i then r[k] else at (list.from xs) (k - i))
    proof
        decreasing size xs
        have Seq.len_uncons xs
        match xs
            x :: rest -> have fill_at (set r i x) (i + 1) rest k
            []        -> auto

# Element `k` of a sequence's array is element `k` of its list.
lemma from_at xs k : Seq s, xs~s, k~Nat, k < Seq.len xs
    ensures (from xs)[k] == at (list.from xs) k
    proof
        have Seq.len_uncons xs
        match xs
            x :: _ -> have fill_at (repeat (Seq.len xs) x) 0 xs k
            []     -> auto

# Element `i` of an array made from `x :: xs`: first `x`, then the elements
# of the array made from `xs`.
export lemma from_cons x xs i : x~a, xs~List a, i~Nat, i <= len xs
    ensures (from (x :: xs))[i] == (if i == 0 then x else (from xs)[i - 1])
    proof
        have list_from_list (x :: xs)
        have list_from_list xs
        have from_at (x :: xs) i
        if i > 0 then have from_at xs (i - 1) else auto

# A list's array has as many elements as the list.
export lemma len_from xs : xs~List a
    ensures len (from xs) == len xs
    proof
        have list_from_list xs

# A list's elements as a list are the list.
lemma list_from_list xs : xs~List a
    ensures list.from xs == xs
    proof
        match xs
            _ :: rest -> have list_from_list rest
            []        -> auto

# The whole of an array, sliced, is the array.
lemma slice_all xs : xs~Array a
    ensures slice xs 0 (len xs) == xs
    proof
        have slice_all_at xs

# Element by element, which proves the arrays equal.
lemma slice_all_at xs : xs~Array a
    ensures forall k : k~Nat, k < len xs, (slice xs 0 (len xs))[k] == xs[k]
    proof
        have slice_at xs 0 (len xs) k

# All but the first element of a slice is a slice.
lemma slice_rest xs i j : xs~Array a, i~Nat, j~Nat, i < j, j <= len xs
    ensures slice (slice xs i j) 1 (j - i) == slice xs (i + 1) j
    proof
        have slice_rest_at xs i j

# Element by element, which proves the arrays equal.
lemma slice_rest_at xs i j : xs~Array a, i~Nat, j~Nat, i < j, j <= len xs
    ensures forall k : k~Nat, k < j - i - 1, (slice (slice xs i j) 1 (j - i))[k] == (slice xs (i + 1) j)[k]
    proof
        have slice_at (slice xs i j) 1 (j - i) k
        have slice_at xs i j (k + 1)
        have slice_at xs (i + 1) j k

# A slice of a slice is a slice.
internal lemma slice_slice xs i j k l : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, k~Nat, l~Nat, k <= l, l <= j - i
    ensures array_slice (array_slice xs i j) k l == array_slice xs (i + k) (i + l)
    proof
        have slice_slice_at xs i j k l

# Element by element, which proves the arrays equal.
lemma slice_slice_at xs i j k l : xs~Array a, i~Nat, j~Nat, i <= j, j <= len xs, k~Nat, l~Nat, k <= l, l <= j - i
    ensures forall m : m~Nat, m < l - k, (array_slice (array_slice xs i j) k l)[m] == (array_slice xs (i + k) (i + l))[m]
    proof
        have slice_at (array_slice xs i j) k l m
        have slice_at xs i j (k + m)
        have slice_at xs (i + k) (i + l) m

# What `fill r i xs` wrote, from `i` on, are the elements of `xs`.
lemma fill_list r i xs : r~Array a, i~Nat, xs~List a, i + Seq.len xs == len r
    ensures list.from (slice (fill r i xs) i (len r)) == xs
    proof
        decreasing size xs
        have Seq.len_uncons xs
        match xs
            x :: rest ->
                let q = fill r i xs
                have fill (set r i x) (i + 1) rest == q
                have fill_at (set r i x) (i + 1) rest i
                have uncons_slice (slice q i (len r))
                have slice_at q i (len r) 0
                have slice_rest q i (len r)
                have fill_list (set r i x) (i + 1) rest
                have q[i] == x
                have list.from (slice q i (len r)) == x :: list.from (slice q (i + 1) (len r))
            []        -> auto

# A list made into an array and back is the same list.
export lemma list_from_from xs : xs~List a
    ensures list.from (from xs) == xs
    proof
        have Seq.len_uncons xs
        match xs
            x :: _ ->
                let r = repeat (Seq.len xs) x
                have fill_list r 0 xs
                have slice_all (fill r 0 xs)
            []     -> auto

# Element `k` of an array's list is element `k` of the array.
lemma at_list_from xs k : xs~Array a, k~Nat, k < len xs
    ensures at (list.from xs) k == xs[k]
    proof
        decreasing len xs
        let rest = slice xs 1 (len xs)
        have uncons_slice xs
        if k > 0
            have at_list_from rest (k - 1)
            have slice_at xs 1 (len xs) (k - 1)
        else
            auto

# An array made into a list and back is the same array.
export lemma from_list_from xs : xs~Array a
    ensures from (list.from xs) == xs
    proof
        have list_from_list (list.from xs)
        have from_list_from_at xs

# Element by element, which proves the arrays equal.
lemma from_list_from_at xs : xs~Array a
    ensures forall k : k~Nat, k < len xs, (from (list.from xs))[k] == xs[k]
    proof
        have list_from_list (list.from xs)
        have from_at (list.from xs) k
        have at_list_from xs k

# `map` is `list.map` on the elements.
export lemma list_from_map f xs : f~(a -> b), xs~Array a
    ensures list.from (map f xs) == list.map f (list.from xs)
    proof
        decreasing len xs
        if len xs > 0
            let rest = slice xs 1 (len xs)
            have uncons_slice xs
            have uncons_slice (map f xs)
            have map_at f xs 0
            have map_rest f xs
            have list_from_map f rest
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
            have from_list_from (map (\x -> x) xs)
            have list_from_map (\x -> x) xs
            have list.map_id (list.from xs)
            have from_list_from xs
    lemma fmap_comp g h xs
        proof
            have from_list_from (map (\x -> g (h x)) xs)
            have from_list_from (map g (map h xs))
            have list_from_map (\x -> g (h x)) xs
            have list_from_map g (map h xs)
            have list_from_map h xs
            have list.map_comp g h (list.from xs)

# ── Sorting ──────────────────────────────────────────────────────────────────
# Stable, by the merge sort of `std.collection.list`.

# `xs` in order (`Ord`).
export fn sort xs -> r : Ord a, xs~Array a, r~Array a, len r == len xs,
                         list.sorted (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort (list.from xs)
    have list_from_from s
    from s

# `xs` in the order of `key` of each element (`Ord`).
export fn sort_as key xs -> r : Ord k, key~(a -> k), xs~Array a, r~Array a, len r == len xs,
                                list.sorted_as key (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort_as key (list.from xs)
    have list_from_from s
    from s

# `xs` in the order `le` gives, which must put any two elements in order
# one way or the other (`total`).
export fn sort_by le xs -> r : le~(a -> a -> Bool), xs~Array a,
                               total: forall x y : x~a, y~a, le x y or le y x,
                               r~Array a, len r == len xs, list.sorted_by le (list.from r), list.perm (list.from xs) (list.from r)
    let s = list.sort_by le (list.from xs)
    have list_from_from s
    from s

lemma from_round_trips
    ensures list.from (from [3, 1, 2]) == [3, 1, 2]
lemma sort_orders
    ensures list.from (sort [3, 1, 2]) == [1, 2, 3]
lemma sort_by_descending
    ensures list.from (sort_by (\x y -> x >= y) [1, 3, 2]) == [3, 2, 1]
lemma repeat_length
    ensures len (repeat 4 7) == 4
lemma set_replaces_element
    ensures list.from (set [1, 2, 3] 1 9) == [1, 9, 3]
lemma slice_middle
    ensures list.from (slice [1, 2, 3, 4] 1 3) == [2, 3]
lemma concat_joins_arrays
    ensures list.from (concat [[1, 2], [], [3]]) == [1, 2, 3]
lemma reverse_backwards
    ensures list.from (reverse [1, 2, 3]) == [3, 2, 1]
lemma map_applies_function
    ensures list.from (map (\x -> x * 2) [1, 2, 3]) == [2, 4, 6]
lemma init_by_index
    ensures list.from (init 4 (\i -> i * i)) == [0, 1, 4, 9]
lemma init_empty
    ensures len (init 0 (\i -> i)) == 0
lemma all_tests_every_element
    ensures all (\x -> x > 0) (from [1, 2, 3]) and not (all (\x -> x > 1) (from [1, 2, 3]))
lemma contains_finds_element
    ensures contains (from [1, 2, 3]) 2 and not (contains (from [1, 2, 3]) 5)
lemma count_occurrences
    ensures count (from [1, 2, 1]) 1 == 2
lemma from_makes_bytes
    ensures from [104, 105] == b"hi"
lemma slice_of_appended
    ensures list.from (slice (from [1, 2, 3] ++ from [4, 5] ++ from [6]) 3 5) == [4, 5]
lemma slice_index_offset
    ensures (slice (from [1, 2, 3, 4]) 1 3)[1] == (from [1, 2, 3, 4])[2]
lemma concat_like_append
    ensures list.from (concat [from [1, 2], from [3]]) == list.from (from [1, 2] ++ concat [from [3]])
lemma append_empty_concat
    ensures list.from (from [1, 2] ++ concat []) == [1, 2]
lemma repeat_elements
    ensures (repeat 3 7)[0] == 7 and (repeat 3 7)[2] == 7
lemma init_elements
    ensures (init 4 (\i -> i * i))[0] == 0 and (init 4 (\i -> i * i))[3] == 9
lemma reverse_elements
    ensures (reverse [1, 2, 3])[0] == 3 and (reverse [1, 2, 3])[2] == 1
lemma from_indexes
    ensures (from [7, 8, 9])[0] == 7 and (from [7, 8, 9])[2] == (from [8, 9])[1]
lemma from_element_widths
    ensures (from [300, 70000])[1] == (from [70000])[0] and (from [-1, 2])[0] == -1
