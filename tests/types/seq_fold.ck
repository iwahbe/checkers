module seq_fold

# `fold` combines a sequence's elements from the first, on any `Seq`:
# lists, strings, arrays, `Bytes` and a program's own instances. Proofs
# know its value on `[]` and on `x :: rest`, and reason about it by
# induction.

import std.array

fn total xs -> r : xs~List Int, r~Int
    fold (\acc x -> acc + x) 0 xs

check total [1, 2, 3] == 6
check total [] == 0

# Characters, left to right.
fn digit n c -> r : n~Int, c~Char, r~Int
    n * 10 + c - c'0'

check fold digit 0 "4096" == 4096
check fold (\acc c -> c :: acc) [] "abc" == [c'c', c'b', c'a']

# Arrays and bytes.
check fold (\acc x -> acc * x) 1 (array.from_list [2, 3, 7]) == 42
check fold (\acc b -> acc + b) 0 b"\x01\x02\x03" == 6

# A program's own sequence: the numbers from `from` down to 1.
export record Countdown
    from~Nat

instance Seq Countdown
    type Elem = Nat
    fn uncons c
        if c.from == 0 then None else Some (c.from, Countdown (c.from - 1))

check fold (\acc x -> x :: acc) [] (Countdown 3) == [1, 2, 3]

# Its value on `[]` and on `x :: rest`, at a list and at any `Seq`.
lemma on_nil f init : f~(Int -> Int -> Int), init~Int
    ensures fold f init [] == init

lemma on_cons f init x rest : f~(Int -> Int -> Int), init~Int, x~Int, rest~List Int
    ensures fold f init (x :: rest) == fold f (f init x) rest

lemma on_uncons f init xs : Seq s, f~(b -> Seq.Elem s -> b), init~b, xs~s
    ensures fold f init xs == match xs
        []        -> init
        x :: rest -> fold f (f init x) rest

# By induction: the sum from an accumulator is the accumulator plus the sum.
fn sum xs -> r : xs~List Int, r~Int
    match xs
        []        -> 0
        x :: rest -> x + sum rest

lemma fold_sum acc xs : acc~Int, xs~List Int
    ensures fold (\a x -> a + x) acc xs == acc + sum xs
    proof
        match xs
            []        -> auto
            x :: rest -> have fold_sum (acc + x) rest

lemma total_sum xs : xs~List Int
    ensures total xs == sum xs
    proof
        have fold_sum 0 xs

# At any `Seq`: counting with `fold` is `Seq.len`.
lemma fold_count acc xs : Seq s, acc~Nat, xs~s
    ensures fold (\n _ -> n + 1) acc xs == acc + Seq.len xs
    proof
        have Seq.len_uncons xs
        match xs
            []        -> auto
            _ :: rest -> have fold_count (acc + 1) rest
