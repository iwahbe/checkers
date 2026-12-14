# An instance's lemma may be proved with a function that takes the
# instance's own dictionary: a proof builds no dictionary, and the
# function relies on none of the class's lemmas (§9.8). The class's lemma
# there is the instance's own.
module lemma_proof_uses_own_dict

class Size a
    fn size_of x -> n : x~a, n~Nat
    lemma small x : x~a
        ensures size_of x <= 1
    lemma tiny x : x~a
        ensures size_of x <= 2

fn twice x -> n : Size a, x~a, n~Nat
    size_of x + size_of x

instance Size Bool
    fn size_of b
        1
    lemma small b
        proof
            have twice b == 2
    lemma tiny b
        proof
            have Size.small b
