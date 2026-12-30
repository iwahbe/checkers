# seq.ck — sequences: the class `Seq`, which `match` takes apart with `[]`,
# `x :: rest` and `[p1, …, pn]`, and the functions on any sequence. Each
# type's instance is in the type's module (`List`'s in
# `std.collection.list`), so this module needs none of them.
module std.seq

import std.core (Bool, True, False, Eq, Nat, Option, Some, None, Size, not, size)

# ── Sequences ────────────────────────────────────────────────────────────────
# On a type with a `Seq` instance other than `List`, `[]` in a `match` means
# `uncons` gave `None`, and `x :: rest` that it gave `Some (x, rest)`.

# A sequence that can be taken apart from the front: `[]`, `x :: rest` and
# `[p1, …, pn]` in a `match` on one.
export class Seq s
    # The elements' type.
    type Elem
    # The pieces `split_at` cuts: a `View` of the sequence, unless an
    # instance cuts pieces of a type of its own.
    type Piece = View s : Seq Piece, Seq.Elem Piece == Elem
    # The first element and the rest, which is smaller (its `size`, what
    # recursion on the rest makes smaller); `None` only when there are none.
    fn uncons xs -> r : xs~s, r~Option (Elem, s),
                        match r
                            None           -> True
                            Some (_, rest) -> size rest < size xs
    # How many elements: as many as `uncons` takes off.
    transparent fn len xs -> n : xs~s, n~Nat
        match xs
            []        -> 0
            _ :: rest -> 1 + Seq.len rest
    # `len` counts what `uncons` takes off.
    lemma len_uncons xs : xs~s
        ensures Seq.len xs == match xs
            []        -> 0
            _ :: rest -> 1 + Seq.len rest
    # Whether `xs` has at least `n` elements, walking at most `n` of them.
    fn at_least n xs -> r : n~Nat, xs~s, r~Bool, r == (Seq.len xs >= n)
        have len_uncons xs
        if n == 0
            True
        else
            match xs
                []        -> False
                _ :: rest -> at_least (n - 1) rest
    # The first `n` elements, a piece of `n`, and the rest after them, the
    # other `Seq.len xs - n`, in time proportional to `n`. Cutting none
    # leaves `xs` itself.
    fn split_at n xs -> r : n~Nat, xs~s, n <= Seq.len xs, r~(Piece, s),
                            match r
                                (piece, rest) -> size rest <= size xs and Seq.len rest + n == Seq.len xs and Seq.len piece == n
                                                 and (n == 0 implies rest == xs)
        have len_uncons xs
        if n == 0
            (View xs 0, xs)
        else
            match xs
                []        -> (View xs 0, xs)
                _ :: rest ->
                    let (_, back) = split_at (n - 1) rest
                    (View xs n, back)
    # Whether `x` is one of the elements: by default, looked for from the
    # first, as `uncons` takes them off.
    transparent fn contains xs x -> r : Eq Elem, xs~s, x~Elem, r~Bool
        match xs
            []        -> False
            y :: rest -> y == x or contains rest x
    # `contains` looks among what `uncons` takes off.
    lemma contains_uncons xs x : Eq Elem, xs~s, x~Elem
        ensures contains xs x == match xs
            []        -> False
            y :: rest -> y == x or contains rest x
    # How many elements equal `x`: at most all of them. By default, counted
    # from the first, as `uncons` takes them off.
    transparent fn count xs x -> n : Eq Elem, xs~s, x~Elem, n~Nat, n <= Seq.len xs
        have len_uncons xs
        match xs
            []        -> 0
            y :: rest -> (if y == x then 1 else 0) + count rest x
    # `count` counts among what `uncons` takes off.
    lemma count_uncons xs x : Eq Elem, xs~s, x~Elem
        ensures count xs x == match xs
            []        -> 0
            y :: rest -> (if y == x then 1 else 0) + count rest x

# A sequence that can be built: `[]` is `nil` and `x :: xs` is `cons x xs`,
# and `[x, y]` is `x :: y :: []`, at any type with an instance. Building is
# matching's inverse: a `match` on `x :: xs` gives back `x` and `xs`.
export class Build s : Seq s
    # `[]`, the sequence of no elements.
    fn nil -> r : r~s, Seq.uncons r == None
    # `x :: xs`: `x`, then the elements of `xs`. A list shares `xs`; an
    # array or a string copies it, in time linear in its length, as
    # `[x] ++ xs` does. A literal `[x, y, z]` is built at once.
    fn cons x xs -> r : x~own Seq.Elem s, xs~own s, r~s, Seq.uncons r == Some (x, xs)

# The first `count` elements of `from`, sharing its storage: the pieces
# `split` cuts from a sequence whose instance cuts none of its own type.
export record View s
    from~s
    count~Nat

# Its size is what its sequence holds, then its count: `uncons` makes both
# smaller. Its pieces are views of the same sequence.
instance Seq (View s) : Seq s
    type Elem = Seq.Elem s
    type Piece = View s
    transparent fn uncons v
        if v.count == 0
            None
        else
            match v.from
                []        -> None
                x :: rest -> Some (x, View rest (v.count - 1))
    # The smaller of its count and its sequence's length.
    transparent fn len v
        let n = Seq.len v.from
        if v.count <= n then v.count else n
    lemma len_uncons v
        proof
            have Seq.len_uncons v.from
    transparent fn at_least n v
        if n <= v.count then Seq.at_least n v.from else False
    transparent fn split_at n v
        (View v.from n, View (seq_drop n v.from) (v.count - n))

# The first `n` elements of `xs`, as a `Seq.Piece`: `split_at`'s piece,
# of `n` elements.
export transparent fn take n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~Seq.Piece s, Seq.len r == n
    let (front, _) = split_at n xs
    front

# What is left of `xs` after its first `n` elements: `split_at`'s rest.
export transparent fn drop n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~s, size r <= size xs, Seq.len r + n == Seq.len xs
    let (_, rest) = split_at n xs
    rest

# The longest prefix of `xs` whose elements satisfy `p`, and the rest after
# it: counted with `uncons`, then cut with `split_at`.
export fn split_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~(Seq.Piece s, s),
                                  match r
                                      (_, rest) -> size rest <= size xs
    split_at (count_while p xs 0) xs

# The longest prefix of `xs` whose elements satisfy `p`: `split_while`'s
# piece.
export fn take_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Seq.Piece s
    let (front, _) = split_while p xs
    front

# What is left of `xs` after the elements at its front satisfying `p`:
# `split_while`'s rest.
export fn drop_while p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~s, size r <= size xs
    let (_, rest) = split_while p xs
    rest

# The elements of `xs` before the first that satisfies `p`, all of them if
# none does, and the rest, from that element on: `split_while` of `p`'s
# negation. Whether the rest is empty tells whether one does.
export fn split_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~(Seq.Piece s, s),
                                  match r
                                      (_, rest) -> size rest <= size xs
    split_while (\x -> not (p x)) xs

# The elements of `xs` before the first that satisfies `p`, all of them if
# none does: `split_until`'s piece.
export fn take_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Seq.Piece s
    take_while (\x -> not (p x)) xs

# What is left of `xs` from the first element that satisfies `p` on, empty
# if none does: `split_until`'s rest.
export fn drop_until p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~s, size r <= size xs
    drop_while (\x -> not (p x)) xs

# The pieces of `xs` between the elements satisfying `p`, which are
# dropped: `k` of them give `k + 1` pieces, empty ones included. They are
# cut as they are taken off, each a `Seq.Piece`; `list.from` makes a list
# of them.
export fn split p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Split s
    Split p xs 1

# The pieces of a sequence between the elements satisfying a predicate:
# what `split` gives. A program takes its pieces off, as of any sequence
# (`[]`, `piece :: rest`, `list.from`). It holds the predicate (`sep`), what
# is left to split (`rest`), and `left`: 1 while there is a piece left to
# take off, and 0 once the last one is taken off.
export abstract record Split s : Seq s
    sep~(Seq.Elem s -> Bool)
    rest~s
    left~Nat

# Each piece is cut as `uncons` takes it off: up to the next element
# satisfying `sep`, which is dropped, or to the end, which is the last
# piece. Its size is what its sequence holds, then `left`: `uncons` makes
# the sequence smaller, or `left` 0.
instance Seq (Split s) : Seq s
    type Elem = Seq.Piece s
    transparent fn uncons v
        if v.left == 0
            None
        else
            let (piece, rest) = split_until v.sep v.rest
            match rest
                []        -> Some (piece, Split v.sep rest 0)
                _ :: more -> Some (piece, Split v.sep more v.left)

# Whether `p` holds for every element of `xs`: `True` when it has none.
export transparent fn all p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Bool
    match xs
        []        -> True
        x :: rest -> p x and all p rest

# Whether `p` holds for some element of `xs`: `False` when it has none.
export transparent fn any p xs -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, r~Bool
    match xs
        []        -> False
        x :: rest -> p x or any p rest

# What holds for every element holds for each one.
export lemma all_contains p xs x : Seq s, Eq (Seq.Elem s), p~(Seq.Elem s -> Bool), xs~s, x~Seq.Elem s,
                                   all p xs, contains xs x
    ensures p x
    proof
        decreasing size xs
        have contains_uncons xs x
        match xs
            y :: rest -> if y == x then auto else have all_contains p rest x
            []        -> auto

# What holds for one element holds for some.
export lemma any_contains p xs x : Seq s, Eq (Seq.Elem s), p~(Seq.Elem s -> Bool), xs~s, x~Seq.Elem s,
                                   contains xs x, p x
    ensures any p xs
    proof
        decreasing size xs
        have contains_uncons xs x
        match xs
            y :: rest -> if y == x then auto else have any_contains p rest x
            []        -> auto

# How many elements at the front of `xs` satisfy `p`, after `n`: at most
# all of them.
fn count_while p xs n -> r : Seq s, p~(Seq.Elem s -> Bool), xs~s, n~Nat, r~Nat, r <= n + Seq.len xs
    have Seq.len_uncons xs
    match xs
        []        -> n
        x :: rest -> if p x then count_while p rest (n + 1) else n

# What is left of `xs` after its first `n` elements (`Seq (View s)`'s
# `split_at`).
fn seq_drop n xs -> r : Seq s, n~Nat, xs~s, n <= Seq.len xs, r~s, size r <= size xs, Seq.len r + n == Seq.len xs
    have Seq.len_uncons xs
    if n == 0
        xs
    else
        match xs
            []        -> xs
            _ :: rest -> seq_drop (n - 1) rest
