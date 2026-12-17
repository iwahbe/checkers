module closed_lemma_proof

# A closed lemma that runs needs no proof: one written for it is never used.

fn double x -> r : x~Int, r~Int
    x + x

lemma doubles_two
    ensures double 2 == 4
    proof
        auto
