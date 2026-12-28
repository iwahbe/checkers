module size_order

# What the prover knows of `size`: the parts a value holds, however deep
# (elements, characters, constructors with fields), and of two with as
# many, their numbers' distances from zero.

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

# Numbers decide only between values with as many parts.
lemma tie l r : l~Tree, r~Tree
    ensures size (Node l 1 r) < size (Node l (-2) r)

lemma parts_first n r : n~Int, r~Tree
    ensures size (Node Leaf n Leaf) < size (Node Leaf 0 (Node Leaf 0 r))

lemma wrapped xs n : xs~List Int, n~Nat
    ensures size (Wrap xs 0) <= size (Wrap xs n)

# Elements are looked into, in a list and in an array.
lemma nested xs ys : xs~List Int, ys~List Int
    ensures size [xs, ys] < size [1 :: xs, ys] and size [[], []] < size [[1, 2, 3]]

lemma nested_array xs ys : xs~Array (List a), ys~Array (List a), size xs < size ys
    ensures size (xs ++ xs) < size (xs ++ ys)

# What `++` makes holds what both hold.
lemma appended xs ys : xs~List a, ys~List a, ys != []
    ensures size xs < size (xs ++ ys)

# A constructor without fields is no part, whatever the type.
lemma no_fields x y : x~Bool, y~Bool
    ensures size x == size y and size Leaf < size (Node Leaf 0 Leaf)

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

# False: a part more outweighs any number, and a shorter list can hold more.
lemma not_more xs n : xs~List Int, n~Nat
    ensures size (Wrap (0 :: xs) 0) <= size (Wrap xs n)    # error E0450

lemma shorter xs ys : xs~List (List Int), ys~List (List Int), len xs < len ys
    ensures size xs < size ys    # error E0450
