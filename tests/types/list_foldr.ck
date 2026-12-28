module list_foldr

# `list.foldr` combines a sequence's elements from the last, on any `Seq`:
# a string's characters come out in order. Proofs know its value on `[]`
# and on `x :: rest`, and reason about it by induction.

import std.collection.list

lemma foldr_string_in_order
    ensures list.foldr (\c acc -> c :: acc) [] "abc" == [c'a', c'b', c'c']

# From the right: `10 - (4 - (1 - 0))`.
fn minus x acc -> r : x~Int, acc~Int, r~Int
    x - acc

lemma foldr_from_right
    ensures list.foldr minus 0 [10, 4, 1] == 7
lemma foldr_empty_list
    ensures list.foldr (\x acc -> x :: acc) [] [] == []

# A program's own sequence: the numbers from `from` down to 1.
export record Countdown
    from~Nat

instance Seq Countdown
    type Elem = Nat
    fn uncons c
        if c.from == 0 then None else Some (c.from, Countdown (c.from - 1))

lemma foldr_own_seq
    ensures list.foldr (\x acc -> x :: acc) [] (Countdown 3) == [3, 2, 1]

# Its value on `[]` and on `x :: rest`, at a list and at any `Seq`.
lemma on_nil f init : f~(Int -> Int -> Int), init~Int
    ensures list.foldr f init [] == init

lemma on_cons f init x rest : f~(Int -> Int -> Int), init~Int, x~Int, rest~List Int
    ensures list.foldr f init (x :: rest) == f x (list.foldr f init rest)

lemma on_uncons f init xs : Seq s, f~(Seq.Elem s -> b -> b), init~b, xs~s
    ensures list.foldr f init xs == match xs
        []        -> init
        x :: rest -> f x (list.foldr f init rest)

# By induction: rebuilding a list with `::` gives it back, and counting
# with `list.foldr` is `Seq.len`, at any `Seq`.
lemma foldr_cons xs : xs~List Int
    ensures list.foldr (\x acc -> x :: acc) [] xs == xs
    proof
        match xs
            []        -> auto
            _ :: rest -> have foldr_cons rest

lemma foldr_count xs : Seq s, xs~s
    ensures list.foldr (\_ n -> n + 1) 0 xs == Seq.len xs
    proof
        have Seq.len_uncons xs
        match xs
            []        -> auto
            _ :: rest -> have foldr_count rest
