module clause_lemma

import clause_lemma.box (Box, get)
import clause_lemma.box

# A lemma about `fmap` at a type applied to the parameters its header's
# clauses mention, used from another module.

lemma by_lemma g b : g~(Int -> Int), b~Box Int Int
    ensures get (fmap g b) == g (get b)
    proof
        have box.get_fmap g b
