module proof_type_have

# `have` of a proof in a variable: every argument, and no more values than
# the `forall`s of what it proves have variables.

lemma zero n : n~Nat
    ensures n + 0 == n

lemma ex n : n~Nat
    ensures forall k : k~Nat, k + n >= n

lemma many n : n~Nat
    ensures 3 + n >= n
    proof
        let f = ex
        have f n 3 4

lemma none n : n~Nat
    ensures n + 0 == n
    proof
        let p = zero n
        have p 4

lemma few n : n~Nat
    ensures n + 0 == n
    proof
        let f = zero
        have f
