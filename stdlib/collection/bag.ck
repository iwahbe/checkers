# bag.ck — finite multisets. The prover sees a `Bag a` as an
# array from values to counts, so facts about permutations need no quantifiers.
# Values are counted by `==`, so the element type must be one `==` compares.
module std.collection.bag

import std.core (Eq, Nat)
import std.seq (Seq)

# A finite multiset of values of type `a`.
export abstract enum Bag a : a~Type

# The multiset of the elements of any sequence (a list, an array, a
# string, a set): each as many times as it is there.
export transparent fn of xs -> b : Seq s, Eq (Seq.Elem s), xs~s, b~Bag (Seq.Elem s)
    match xs
        []        -> empty
        x :: rest -> add x (of rest)

# How many of `b`'s values equal `x`.
export fn count x b -> n : Eq a, x~a, b~Bag a, n~Nat
    __builtin

# The union of two multisets: counts add up.
export fn sum a b -> c : Eq t, a~Bag t, b~Bag t, c~Bag t
    __builtin

# The multiset of no values.
fn empty -> b : Eq a, b~Bag a
    __builtin

# `b` with one more `x`: updated in place where nothing else refers to it.
fn add x b -> c : Eq a, x~a, b~Bag a, c~Bag a
    __builtin
