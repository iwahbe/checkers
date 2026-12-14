# An instance's lemma proved with a function at the instance's own
# dictionary, where the function relies on the class's lemmas (a `have`
# of one, directly or through what it uses): the proof would rely on
# itself (§9.8).
module lemma_proof_relies_on_itself

class Size a
    fn size_of x -> n : x~a, n~Nat
    lemma small x : x~a
        ensures size_of x <= 1

fn twice x -> n : Size a, x~a, n~Nat, n <= 2
    have small x
    size_of x + size_of x

lemma bounded x : Size a, x~a
    ensures size_of x <= 1
    proof
        have small x

fn twice_by x -> n : Size a, x~a, n~Nat, n <= 2
    have bounded x
    size_of x + size_of x

instance Size Bool
    fn size_of b
        5
    lemma small b
        proof
            have twice b <= 2

instance Size Unit
    fn size_of u
        5
    lemma small u
        proof
            have twice_by u <= 2
