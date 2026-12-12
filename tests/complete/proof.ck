module proof

# In a proof (#626): `auto`, `admit` and lemmas.
import std.collection.list

lemma length_nonneg xs : xs~List Int
    ensures len xs >= 0
    proof
        match xs
            []        -> auto
            _ :: rest -> ‸

# After `have`: lemmas only, and classes for their lemmas.
lemma twice xs : xs~List Int
    ensures len xs >= 0
    proof
        have ‸

# A proof's first line: `decreasing` too.
lemma first n : n~Nat
    ensures n >= 0
    proof
        ‸
