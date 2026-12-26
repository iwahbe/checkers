module closed_lemma_false

# A closed lemma whose statement runs to `False` is an error showing the
# two sides of its comparison, never the prover's failure to prove it.

fn walk n acc -> r : n~Nat, acc~Nat, r~Nat
    decreasing n
    if n == 0 then acc else walk (n - 1) (acc + 1)

lemma walks_wrong
    ensures walk 1000 0 == 999

lemma by_let
    let n = walk 3 0
    ensures n + 1 == 5

lemma not_a_comparison
    ensures walk 2 0 < 2
