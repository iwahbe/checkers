module seq_one_len

import std.collection.list
import std.collection.set

# `len`, `contains`, `count`, `all` and `any` are one each, for every
# sequence.
check len [1, 2, 3] == 3 and len b"ab" == 2 and len "€x" == 2
check len (set.from [3, 1, 3]) == 2
check contains [1, 2] 2 and contains b"ab" 98 and contains "€x" c'x'
check contains (set.from [3, 1]) 3 and not (contains (set.from [3, 1]) 2)
check count 1 [1, 2, 1] == 2 and count c'a' "banana" == 3 and count 3 (set.from [3, 3]) == 1
check all (\x -> x > 0) [1, 2] and not (any (\x -> x > 98) b"ab")

# What a caller knows without `have`: `count`'s bound, at any sequence.
fn bounded x xs -> n : Seq s, Eq (Seq.Elem s), x~Seq.Elem s, xs~s, n~Nat, n <= len xs
    count x xs

# At a known instance, the values of the empty cases.
fn empty_all p -> r : p~(Int -> Bool), r~Bool, r == True
    all p (the (List Int) [])

fn empty_contains x -> r : x~U8, r~Bool, r == False
    contains b"" x

# The lemmas relate `all` and `any` to `contains`, at any sequence.
lemma holds p xs x : Seq s, Eq (Seq.Elem s), p~(Seq.Elem s -> Bool), xs~s, x~Seq.Elem s, all p xs, contains xs x
    ensures p x
    proof
        have all_contains p xs x

# `len` is a function like any other.
check list.map len [[1], [2, 3]] == [1, 2]
