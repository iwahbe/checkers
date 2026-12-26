# list.ck — immutable singly linked lists, and functions on them.
module std.collection.list

import std.core (Bool, True, False, Eq, Functor, Nat, Option, Some, None, Ord, antisym, fmap, fmap_comp, fmap_id, le, not, size, total, trans)
import std.seq (Build, Seq, contains, drop, len, take)
import std.collection.bag (Bag, sum)
import std.collection.bag

# An immutable singly linked list: `[]` or `x :: xs`.
export enum List a : a~Type
    Nil
    Cons x xs : x~a, xs~List a

# Lists by their first elements where they differ; a list before any longer
# one that starts with it.
instance Ord (List a) : Ord a
    transparent fn le xs ys
        match xs
            []      -> True
            x :: xr ->
                match ys
                    []      -> False
                    y :: yr -> Ord.le x y and (not (Ord.le y x) or le xr yr)
    lemma trans xs ys zs
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            match zs
                                []      -> auto
                                z :: zr ->
                                    have Ord.trans x y z
                                    if Ord.le z x
                                        have Ord.trans y z x
                                        have Ord.trans z x y
                                        have trans xr yr zr
                                    else
                                        auto
    lemma total xs ys
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            have Ord.total x y
                            have total xr yr
    lemma antisym xs ys
        proof
            match xs
                []      -> auto
                x :: xr ->
                    match ys
                        []      -> auto
                        y :: yr ->
                            have Ord.antisym x y
                            have antisym xr yr

instance Functor List
    transparent fn fmap g xs
        match xs
            []        -> []
            x :: rest -> g x :: fmap g rest
    lemma fmap_id xs
        proof
            match xs
                []        -> auto
                _ :: rest -> have fmap_id rest
    lemma fmap_comp g h xs
        proof
            match xs
                []        -> auto
                _ :: rest -> have fmap_comp g h rest

# A list's `match` is built in; this instance is for generic code.
# Its pieces are lists: a prefix's cells are reused where the list isn't
# shared, and copied where it is.
instance Seq (List a)
    type Elem = a
    type Piece = List a
    transparent fn uncons xs
        match xs
            []        -> None
            x :: rest -> Some (x, rest)
    transparent fn split_at n xs
        let rest = list_drop n xs
        (list_take n xs, rest)

# Built in, as its `match` is; this instance is for generic code.
instance Build (List a)
    transparent fn nil
        []
    transparent fn cons x xs
        x :: xs

# The first `n` elements of `xs` (all of them if it is shorter): its cells,
# reused where it isn't shared.
fn list_take n xs -> r : n~Nat, xs~List a, n <= Seq.len xs, r~List a, Seq.len r == n
    match xs
        []        -> []
        x :: rest -> if n == 0 then [] else x :: list_take (n - 1) rest

# What is left of `xs` after its first `n` elements.
fn list_drop n xs -> r : n~Nat, xs~List a, n <= Seq.len xs, r~List a, size r <= size xs, Seq.len r + n == Seq.len xs
    match xs
        []        -> xs
        _ :: rest -> if n == 0 then xs else list_drop (n - 1) rest

# `f` applied to each element, in order. `f` is called only with elements
# of `xs`, so it may assume `contains xs x`. Its length is `xs`'s, which
# the lemma `len_map` says rather than this signature: a promise here
# would be a fact in every query about a `map`, wanted or not.
export transparent fn map f xs -> ys : f~(x~a -> b, contains xs x), xs~List a, ys~List b
    match xs
        []        -> []
        x :: rest -> f x :: map f rest

# Whether `p` holds for every element (`True` for an empty list). `p` is
# called only with elements of `xs`, so it may assume `contains xs x`.
export transparent fn all p xs -> r : p~(x~a -> Bool, contains xs x), xs~List a, r~Bool
    match xs
        []        -> True
        x :: rest -> p x and all p rest

# Whether `p` holds for some element (`False` for an empty list). `p` is
# called only with elements of `xs`, so it may assume `contains xs x`:
#
# ```
# lemma any_finds_match
#     ensures any (\x -> x > 2) [1, 2, 3]
# lemma any_of_empty
#     ensures not (any (\x -> x > 2) [])
# ```
export transparent fn any p xs -> r : p~(x~a -> Bool, contains xs x), xs~List a, r~Bool
    match xs
        []        -> False
        x :: rest -> p x or any p rest

# `p` holds for some element exactly when it doesn't fail for every one.
export lemma any_all p xs : p~(x~a -> Bool, contains xs x), xs~List a
    ensures any p xs == not (all (\x -> not (p x)) xs)
    proof
        match xs
            []        -> auto
            _ :: rest -> have any_all p rest

# `p` holds for every element exactly when it fails for none.
export lemma all_any p xs : p~(x~a -> Bool, contains xs x), xs~List a
    ensures all p xs == not (any (\x -> not (p x)) xs)
    proof
        match xs
            []        -> auto
            _ :: rest -> have all_any p rest

# The elements of any sequence (a list, an array, a string) combined from
# the first: `f` applied to `init` and the first element, then to what it
# gave and the second, and so on; `init` when there are none. A loop: it
# takes constant stack, however long the sequence.
#
# ```
# lemma foldl_sums
#     ensures foldl (\acc x -> acc + x) 0 [1, 2, 3] == 6
# lemma foldl_reverses_string
#     ensures foldl (\acc c -> c :: acc) [] "abc" == [c'c', c'b', c'a']
# ```
export transparent fn foldl f init xs -> r : Seq s, f~(b -> Seq.Elem s -> b), init~b, xs~s, r~b
    match xs
        []        -> init
        x :: rest -> foldl f (f init x) rest

# The elements of any sequence (a list, an array, a string, a set), in
# order, as a list: `from "ab"` is `[c'a', c'b']`.
export transparent fn from xs -> r : Seq s, xs~s, r~List (Seq.Elem s), len r == Seq.len xs
    have Seq.len_uncons xs
    match xs
        x :: rest -> x :: from rest
        []        -> []

lemma from_keeps_list
    ensures from [3, 1] == [3, 1]

# The elements of any sequence (a list, an array, a string) combined from
# the last: `f` applied to the first element and what combining the rest
# gives, and to the last element and `init`; `init` when there are none.
# Not a loop: each element takes stack until the rest is combined, so the
# stack grows with the sequence's length (`foldl` doesn't).
#
# ```
# lemma foldr_from_last
#     ensures foldr (\x acc -> acc * 10 + x) 0 [1, 2, 3] == 321
# lemma foldr_keeps_order
#     ensures foldr (\c acc -> c :: acc) [] "abc" == [c'a', c'b', c'c']
# ```
export transparent fn foldr f init xs -> r : Seq s, f~(Seq.Elem s -> b -> b), init~b, xs~s, r~b
    match xs
        []        -> init
        x :: rest -> f x (foldr f init rest)

# The elements in reverse order: as many as `xs` has.
export transparent fn reverse xs -> ys : xs~List a, ys~List a, len ys == len xs
    have len_rev_onto xs []
    reverse_onto xs []

fn reverse_onto xs acc -> ys : xs~List a, acc~List a, ys~List a
    match xs
        []        -> acc
        x :: rest -> reverse_onto rest (x :: acc)

# The first component of each pair.
export transparent fn keys pairs -> ks : pairs~List (k, v), ks~List k
    match pairs
        []               -> []
        (key, _) :: rest -> key :: keys rest

# The value of the first pair whose key is `key`, if there is one.
export transparent fn lookup key pairs -> r : Eq k, key~k, pairs~List (k, v), r~Option v
    match pairs
        []             -> None
        (y, d) :: rest -> if y == key then Some d else lookup key rest

# Whether no element occurs twice.
export transparent fn unique xs -> r : Eq a, xs~List a, r~Bool
    match xs
        []        -> True
        x :: rest -> not (contains rest x) and unique rest

# The largest element, or 0 for an empty list.
export transparent fn max_of xs -> m : xs~List Nat, m~Nat
    match xs
        []        -> 0
        x :: rest ->
            let m = max_of rest
            if x > m then x else m

# Splitting a list and joining the halves gives it back.
export lemma take_drop n xs : n~Nat, xs~List a, n <= len xs
    ensures take n xs ++ drop n xs == xs
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match n
                    0 -> auto
                    _ -> have take_drop (n - 1) rest

# Dropping at most `len xs` elements from `xs ++ ys` drops them from `xs`
# (`xs ++ ys` has at least as many: `len_append`).
export lemma drop_append_within n xs ys : n~Nat, xs~List a, ys~List a, n <= len xs
    ensures len (xs ++ ys) == len xs + len ys and drop n (xs ++ ys) == drop n xs ++ ys
    proof
        have len_append xs ys
        match xs
            []        -> auto
            _ :: rest ->
                match n
                    0 -> auto
                    _ -> have drop_append_within (n - 1) rest ys

# Dropping all of `xs` from `xs ++ ys` leaves `ys`.
export lemma drop_append xs ys : xs~List a, ys~List a
    ensures len (xs ++ ys) == len xs + len ys and drop (len xs) (xs ++ ys) == ys
    proof
        have drop_append_within (len xs) xs ys

# Dropping at least `len xs` elements from `xs ++ ys` drops the rest from `ys`.
export lemma drop_append_past n xs ys : n~Nat, xs~List a, ys~List a, n >= len xs, n <= len xs + len ys
    ensures len (xs ++ ys) == len xs + len ys and drop n (xs ++ ys) == drop (n - len xs) ys
    proof
        have len_append xs ys
        match xs
            []        -> auto
            _ :: rest -> have drop_append_past (n - 1) rest ys

# The elements of `xs ++ ys` are those of `xs` and those of `ys`.
export lemma bag_append xs ys : xs~List a, ys~List a
    ensures bag.of (xs ++ ys) == sum (bag.of xs) (bag.of ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have bag_append rest ys

# Whether each element comes before the next or with it (`Ord`).
export transparent fn sorted xs -> r : Ord a, xs~List a, r~Bool
    decreasing len xs
    match xs
        x :: y :: rest -> le x y and sorted (y :: rest)
        _              -> True

# Whether each element comes before the next or with it, by `le`.
export transparent fn sorted_by le xs -> r : le~(a -> a -> Bool), xs~List a, r~Bool
    decreasing len xs
    match xs
        x :: y :: rest -> le x y and sorted_by le (y :: rest)
        _              -> True

# Whether each element's key comes before the next one's or with it.
export transparent fn sorted_as key xs -> r : Ord k, key~(a -> k), xs~List a, r~Bool
    decreasing len xs
    match xs
        x :: y :: rest -> le (key x) (key y) and sorted_as key (y :: rest)
        _              -> True

# `ys` is a rearrangement of `xs`: the same elements, as often.
export transparent fn perm xs ys -> r : Eq a, xs~List a, ys~List a, r~Bool
    bag.of xs == bag.of ys

# ── Sorting ──────────────────────────────────────────────────────────────────
# One stable merge sort, `sort_by`, in O(n log n) comparisons, proved to give
# a sorted permutation of its input; `sort_as` and `sort` are through it.

# `xs` in order (`Ord`).
export fn sort xs -> r : Ord a, xs~List a, r~List a, sorted r, perm xs r, len r == len xs
    let r = sort_as (\x -> x) xs
    have sorted_as_id r
    r

# `xs` in the order of `key` of each element (`Ord`): `sort_as (\p -> p.age)`.
export fn sort_as key xs -> r : Ord k, key~(a -> k), xs~List a, r~List a, sorted_as key r, perm xs r, len r == len xs
    have total_key key
    let r = sort_by (\x y -> le (key x) (key y)) xs
    have sorted_by_key key r
    r

# The order of keys is total, as `Ord` says.
lemma total_key key : Ord k, key~(a -> k)
    ensures forall x y : x~a, y~a, le (key x) (key y) or le (key y) (key x)
    proof
        have total (key x) (key y)

# In the order of a key is in the order of comparing keys.
lemma sorted_by_key key xs : Ord k, key~(a -> k), xs~List a
    ensures sorted_by (\x y -> le (key x) (key y)) xs == sorted_as key xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have sorted_by_key key rest

# In order by the identity is in order.
lemma sorted_as_id xs : Ord a, xs~List a
    ensures sorted_as (\x -> x) xs == sorted xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have sorted_as_id rest

# `xs` in the order `le` gives, which must put any two elements in order
# one way or the other (`total`).
export fn sort_by le xs -> r : le~(a -> a -> Bool), xs~List a,
                               total: forall x y : x~a, y~a, le x y or le y x,
                               r~List a, sorted_by le r, perm xs r, len r == len xs
    decreasing len xs
    match xs
        _ :: _ :: rest ->
            have len xs == 2 + len rest
            let k = len xs / 2
            let front = take k xs
            let back = drop k xs
            have take_drop k xs
            have bag_append front back
            let a = sort_by le front
            let b = sort_by le back
            have bag_append a b
            merge_by le a b
        _              -> xs

fn merge_by le xs ys -> r : le~(a -> a -> Bool), xs~List a, ys~List a, sorted_by le xs, sorted_by le ys,
                            total: forall x y : x~a, y~a, le x y or le y x,
                            r~List a, sorted_by le r, perm (xs ++ ys) r, head r == head xs or head r == head ys,
                            len r == len xs + len ys
    decreasing len xs + len ys
    match xs
        []      -> ys
        x :: xr ->
            match ys
                []      ->
                    have append_nil xs
                    xs
                y :: yr ->
                    have total x y
                    if le x y
                        x :: merge_by le xr ys
                    else
                        have perm_middle xs y yr
                        y :: merge_by le xs yr

lemma sort_orders_ints
    ensures sort [3, 1, 2, 2] == [1, 2, 2, 3]
lemma sort_orders_chars
    ensures sort [c'p', c'a', c'f'] == [c'a', c'f', c'p']
lemma sort_as_by_key
    ensures sort_as (\x -> x * x) [-3, 2, 1] == [1, 2, -3]
lemma sort_by_descending
    ensures sort_by (\x y -> x >= y) [1, 3, 2] == [3, 2, 1]

# The first element, if there is one.
export transparent fn head xs -> r : xs~List a, r~Option a
    match xs
        []     -> None
        x :: _ -> Some x

# `drop i xs` has a first element exactly when `i` is a position in `xs`.
export lemma head_drop i xs : i~Nat, xs~List a, i <= len xs
    ensures (head (drop i xs) != None) == (i < len xs)
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match i
                    0 -> auto
                    _ -> have head_drop (i - 1) rest

# The element at position `i` of `map f xs` is `f` of the element at `i`
# in `xs`; neither has one when `i` is the end (`map f xs` is as long as
# `xs`: `len_map`).
export lemma head_drop_map f i xs : f~(a -> b), i~Nat, xs~List a, i <= len xs
    ensures len (map f xs) == len xs and head (drop i (map f xs)) == fmap f (head (drop i xs))
    proof
        have len_map f xs
        match xs
            []        -> auto
            _ :: rest ->
                match i
                    0 -> auto
                    _ -> have head_drop_map f (i - 1) rest

# When `x` is the element at position `i`, `drop i xs` is `x` followed by
# `drop (i + 1) xs`.
export lemma drop_cons_head i xs x : i~Nat, xs~List a, x~a, i < len xs, head (drop i xs) == Some x
    ensures drop i xs == x :: drop (i + 1) xs
    proof
        match xs
            []        -> auto
            _ :: rest ->
                match i
                    0 -> auto
                    _ -> have drop_cons_head (i - 1) rest x

# Moving an element to the front keeps the same elements.
export lemma perm_middle xs y ys : xs~List a, y~a, ys~List a
    ensures perm (xs ++ (y :: ys)) (y :: (xs ++ ys))
    proof
        match xs
            []        -> auto
            _ :: rest -> have perm_middle rest y ys

# ── Lemmas about uniqueness and reversal ─────────────────────────────────────

# Adding a new element to a list without repeats keeps it without repeats.
export lemma unique_cons x xs : x~a, xs~List a, not (contains xs x), unique xs
    ensures unique (x :: xs)
    proof
        auto

# The maximum of a longer list is at least its head and the old maximum.
export lemma max_of_cons x xs : x~Nat, xs~List Nat
    ensures x <= max_of (x :: xs) and max_of xs <= max_of (x :: xs)
    proof
        auto

# Mapping the identity changes nothing.
export lemma map_id xs : xs~List a
    ensures map (\x -> x) xs == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have map_id rest

# Mapping `h` then `g` is mapping both at once.
export lemma map_comp g h xs : g~(b -> c), h~(a -> b), xs~List a
    ensures map (\x -> g (h x)) xs == map g (map h xs)
    proof
        match xs
            []        -> auto
            _ :: rest -> have map_comp g h rest

# Appending the empty list changes nothing.
export lemma append_nil xs : xs~List a
    ensures xs ++ [] == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have append_nil rest

# `xs ++ ys` is as long as `xs` and `ys` together.
export lemma len_append xs ys : xs~List a, ys~List a
    ensures len (xs ++ ys) == len xs + len ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have len_append rest ys

# `++` is associative.
export lemma append_assoc xs ys zs : xs~List a, ys~List a, zs~List a
    ensures (xs ++ ys) ++ zs == xs ++ (ys ++ zs)
    proof
        match xs
            []        -> auto
            _ :: rest -> have append_assoc rest ys zs

lemma rev_onto_app xs acc : xs~List a, acc~List a
    ensures reverse_onto xs acc == reverse_onto xs [] ++ acc
    proof
        match xs
            []        -> auto
            x :: rest ->
                have rev_onto_app rest (x :: acc)
                have rev_onto_app rest [x]
                have append_assoc (reverse_onto rest []) [x] acc

lemma len_rev_onto xs acc : xs~List a, acc~List a
    ensures len (reverse_onto xs acc) == len xs + len acc
    proof
        match xs
            []        -> auto
            x :: rest -> have len_rev_onto rest (x :: acc)

# Mapping keeps a list's length.
export lemma len_map f xs : f~(x~a -> b, contains xs x), xs~List a
    ensures len (map f xs) == len xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have len_map f rest

# A list of pairs has as many keys as pairs.
export lemma len_keys ps : ps~List (k, v)
    ensures len (keys ps) == len ps
    proof
        match ps
            []        -> auto
            _ :: rest -> have len_keys rest

lemma keys_rev_onto ps acc : ps~List (k, v), acc~List (k, v)
    ensures keys (reverse_onto ps acc) == reverse_onto (keys ps) (keys acc)
    proof
        match ps
            []        -> auto
            p :: rest -> have keys_rev_onto rest (p :: acc)

# The keys of a reversed list are the reversed keys.
export lemma keys_reverse ps : ps~List (k, v)
    ensures keys (reverse ps) == reverse (keys ps)
    proof
        have keys_rev_onto ps []

lemma contains_rev_onto xs acc y : xs~List a, acc~List a, y~a
    ensures contains (reverse_onto xs acc) y == (contains xs y or contains acc y)
    proof
        match xs
            []        -> auto
            x :: rest -> have contains_rev_onto rest (x :: acc) y

# No element of `xs` is in `ys`.
fn disjoint xs ys -> r : Eq a, xs~List a, ys~List a, r~Bool
    match xs
        []        -> True
        x :: rest -> not (contains ys x) and disjoint rest ys

lemma disjoint_nil xs : xs~List a
    ensures disjoint xs []
    proof
        match xs
            []        -> auto
            _ :: rest -> have disjoint_nil rest

lemma disjoint_cons xs ys x : xs~List a, ys~List a, x~a, disjoint xs ys, not (contains xs x)
    ensures disjoint xs (x :: ys)
    proof
        match xs
            []        -> auto
            _ :: rest -> have disjoint_cons rest ys x

lemma unique_rev_onto xs acc : xs~List a, acc~List a, unique xs, unique acc, disjoint xs acc
    ensures unique (reverse_onto xs acc)
    proof
        match xs
            []        -> auto
            x :: rest ->
                have disjoint_cons rest acc x
                have unique_rev_onto rest (x :: acc)

# Reversing keeps a list without repeats.
export lemma unique_reverse xs : xs~List a, unique xs
    ensures unique (reverse xs)
    proof
        have disjoint_nil xs
        have unique_rev_onto xs []

# Moving `x` from the reversed prefix onto the rest keeps the whole.
export lemma reverse_cons_append acc x rest : acc~List a, x~a, rest~List a
    ensures reverse (x :: acc) ++ rest == reverse acc ++ (x :: rest)
    proof
        have rev_onto_app acc [x]
        have append_assoc (reverse_onto acc []) [x] rest

# The keys of an append are the appended keys.
export lemma keys_append xs ys : xs~List (k, v), ys~List (k, v)
    ensures keys (xs ++ ys) == keys xs ++ keys ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have keys_append rest ys

# An element of `xs ++ ys` is an element of `xs` or of `ys`.
export lemma contains_append xs ys y : xs~List a, ys~List a, y~a
    ensures contains (xs ++ ys) y == (contains xs y or contains ys y)
    proof
        match xs
            []        -> auto
            _ :: rest -> have contains_append rest ys y

# Reversing doesn't change which elements a list has.
export lemma contains_reverse xs y : xs~List a, y~a
    ensures contains (reverse xs) y == contains xs y
    proof
        have contains_rev_onto xs [] y

# In a list without repeats, an element is not also earlier in it.
export lemma unique_split xs y ys : xs~List a, y~a, ys~List a, unique (xs ++ (y :: ys))
    ensures not (contains xs y)
    proof
        match xs
            []        -> auto
            x :: rest ->
                have contains_append rest (y :: ys) x
                have unique_split rest y ys

# Looking up in `xs ++ ys` looks in `xs`, then in `ys`.
lemma lookup_append key xs ys : Eq k, key~k, xs~List (k, v), ys~List (k, v)
    ensures lookup key (xs ++ ys) == match lookup key xs
        Some d -> Some d
        None   -> lookup key ys
    proof
        match xs
            []        -> auto
            _ :: rest -> have lookup_append key rest ys

# Looking up in a reversed list finds the last pair with the key: in the
# reversed rest, else in the first pair.
internal lemma lookup_reverse_cons key p rest : Eq k, key~k, p~(k, v), rest~List (k, v)
    ensures lookup key (reverse (p :: rest)) == match lookup key (reverse rest)
        Some d -> Some d
        None   -> lookup key [p]
    proof
        have rev_onto_app rest [p]
        have lookup_append key (reverse_onto rest []) [p]
