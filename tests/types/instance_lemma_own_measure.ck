module instance_lemma_own_measure

# An instance's lemma that uses the class's at the instance's own type is an
# induction: its measure must get smaller.
class Bare t
    fn bare x n -> r : x~t, n~Nat, r~Int
    lemma seven x n : x~t, n~Nat
        ensures bare x n == 7

instance Bare Int
    fn bare x n
        3
    lemma seven x n
        proof
            decreasing n
            have Bare.seven x n
            auto
