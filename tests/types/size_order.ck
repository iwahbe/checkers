module size_order

# What the prover knows of `size`: a list or an array has more than a
# shorter one, a value of a recursive type more than its parts of that
# type, a record the sum of its fields', a number its distance from zero.

import std.collection.array

export enum Tree
    Leaf
    Node l v r : l~Tree, v~Int, r~Tree

export record Wrap
    items~List Int
    count~Nat

lemma cell x xs : x~Int, xs~List Int
    ensures size xs < size (x :: xs)

lemma node l v r : l~Tree, v~Int, r~Tree
    ensures size l < size (Node l v r) and size r < size (Node l v r)

# Elements aren't looked into.
lemma element l v w r : l~Tree, v~Int, w~Int, r~Tree
    ensures size (Node l v r) == size (Node l w r)

lemma wrapped xs n : xs~List Int, n~Nat
    ensures size (Wrap xs n) == size (Wrap xs 0) or n > 0

lemma numbers n : n~Int
    ensures size n == size (-n)

lemma slices xs : xs~Bytes, len xs > 0
    ensures size (array.slice xs 1 (len xs)) < size xs

# A string's size is its characters, as `len` counts them.
lemma chars s t : s~String, t~String, len s < len t
    ensures size s < size t

# A size as a measure, written and guessed.
export fn depth t -> n : t~Tree, n~Nat
    decreasing size t
    match t
        Leaf       -> 0
        Node l _ r -> 1 + depth l + depth r

export fn down n -> r : n~Int, r~Nat
    decreasing size n
    if n == 0 then 0 else if n > 0 then 1 + down (n - 1) else 1 + down (n + 1)

export fn halves xs -> n : xs~List Int, n~Nat
    match xs
        []             -> 0
        _ :: _ :: rest -> 1 + halves rest
        _ :: rest      -> halves rest

# A false claim: a record's size is its fields' sum, so one with more in
# one field and less in another may be either.
lemma not_more xs n : xs~List Int, n~Nat
    ensures size (Wrap xs n) < size (Wrap (0 :: xs) 0)    # error E0450
