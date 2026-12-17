module closed_lemma_proof

# A closed lemma that runs takes no proof: one written for it would never be
# used, so it is an error.

fn double x -> r : x~Int, r~Int
    x + x

lemma doubles_two
    ensures double 2 == 4
    proof
        auto
