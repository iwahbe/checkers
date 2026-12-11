# bag.ck — finite multisets. The prover sees a `Bag a` as an
# array from values to counts, so facts about permutations need no quantifiers.
# Values are counted by `==`, so the element type must be one `==` compares.
module std.bag

import std.core (Eq, List, Nat)

# A finite multiset of values of type `a`.
export abstract enum Bag a : a~Type

# The multiset of a list's elements.
export fn of xs -> b : Eq a, xs~List a, b~Bag a
    __builtin

# How many of `b`'s values equal `x`.
export fn count x b -> n : Eq a, x~a, b~Bag a, n~Nat
    __builtin

# The union of two multisets: counts add up.
export fn sum a b -> c : Eq t, a~Bag t, b~Bag t, c~Bag t
    __builtin
