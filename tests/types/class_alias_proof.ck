module class_alias_proof

# A class used at a refinement alias in a proof is checked at that call, as in
# a body: not at any arguments.

class Make t
    fn make n -> r : n~Int, r~t

instance Make Int
    fn make n
        n

lemma right n : n~Int
    ensures True
    proof
        have the Nat (make 1) == 1
        auto

lemma wrong n : n~Int
    ensures True
    proof
        have the Nat (make n) == n
        auto
