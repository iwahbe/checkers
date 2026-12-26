module list_foldl

# `list.foldl` combines a sequence's elements from the first, on any `Seq`:
# lists, strings, arrays, `Bytes` and a program's own instances. Proofs
# know its value on `[]` and on `x :: rest`, and reason about it by
# induction.

import std.collection.array
import std.collection.list

fn total xs -> r : xs~List Int, r~Int
    list.foldl (\acc x -> acc + x) 0 xs

lemma total_adds
    ensures total [1, 2, 3] == 6
lemma total_empty
    ensures total [] == 0

# Characters, left to right.
fn digit n c -> r : n~Int, c~Char, r~Int
    n * 10 + c - c'0'

lemma foldl_string_digits
    ensures list.foldl digit 0 "4096" == 4096
lemma foldl_string_reverses
    ensures list.foldl (\acc c -> c :: acc) [] "abc" == [c'c', c'b', c'a']

# Arrays and bytes.
lemma foldl_array_product
    ensures list.foldl (\acc x -> acc * x) 1 (array.from [2, 3, 7]) == 42
lemma foldl_bytes_sum
    ensures the Int (list.foldl (\acc b -> acc + b) 0 b"\x01\x02\x03") == 6

# A program's own sequence: the numbers from `from` down to 1.
export record Countdown
    from~Nat

instance Seq Countdown
    type Elem = Nat
    fn uncons c
        if c.from == 0 then None else Some (c.from, Countdown (c.from - 1))

lemma foldl_own_seq
    ensures list.foldl (\acc x -> x :: acc) [] (Countdown 3) == [1, 2, 3]

# Its value on `[]` and on `x :: rest`, at a list and at any `Seq`.
lemma on_nil f init : f~(Int -> Int -> Int), init~Int
    ensures list.foldl f init [] == init

lemma on_cons f init x rest : f~(Int -> Int -> Int), init~Int, x~Int, rest~List Int
    ensures list.foldl f init (x :: rest) == list.foldl f (f init x) rest

lemma on_uncons f init xs : Seq s, f~(b -> Seq.Elem s -> b), init~b, xs~s
    ensures list.foldl f init xs == match xs
        []        -> init
        x :: rest -> list.foldl f (f init x) rest

# By induction: the sum from an accumulator is the accumulator plus the sum.
fn sum xs -> r : xs~List Int, r~Int
    match xs
        []        -> 0
        x :: rest -> x + sum rest

lemma foldl_sum acc xs : acc~Int, xs~List Int
    ensures list.foldl (\a x -> a + x) acc xs == acc + sum xs
    proof
        match xs
            []        -> auto
            x :: rest -> have foldl_sum (acc + x) rest

lemma total_sum xs : xs~List Int
    ensures total xs == sum xs
    proof
        have foldl_sum 0 xs

# At any `Seq`: counting with `list.foldl` is `Seq.len`.
lemma foldl_count acc xs : Seq s, acc~Nat, xs~s
    ensures list.foldl (\n _ -> n + 1) acc xs == acc + Seq.len xs
    proof
        have Seq.len_uncons xs
        match xs
            []        -> auto
            _ :: rest -> have foldl_count (acc + 1) rest
