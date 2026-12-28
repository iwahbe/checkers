module axiom_abstract

# An abstract type's values are those its module makes: there is no `Idx n`
# for every `n`.
import axiom_abstract.idx (Idx, bound)

fn outer n i -> r : n~Int, i~Idx n, r~Int
    bound n i

# Not at `n = 0`, where `p` is `None`.
lemma wrong n p : n~Int, p~Option (Idx n)
    ensures match p
        Some i -> outer n i != -7 or True
        None   -> n > 0
