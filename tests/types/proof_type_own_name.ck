module proof_type_own_name

# A program's own `Proof` is another type, and told from a proof's.

record Proof a
    x~a

lemma zero n : n~Nat
    ensures n + 0 == n

fn given n -> r : n~Nat, r~Proof Nat
    zero n

lemma ends n : n~Nat
    ensures n == n
    proof
        Proof n
