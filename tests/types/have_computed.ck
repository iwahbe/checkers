module have_computed

# A `have` gives the prover the fact it states, though the type checker
# computes that fact to `True` (`walk` doesn't depend on `c`): the goal needs
# `walk c 10000 == 10000` inside a call the type checker can't compute.

fn walk c n -> r : c~Int, n~Nat, r~Nat
    if n == 0 then 0 else 1 + walk c (n - 1)

fn guarded c n -> r : c~Int, n~Nat, r~Option Nat
    if c > 0 then Some (walk c n) else None

lemma by_have c : c~Int, c > 0
    ensures guarded c 10000 == Some 10000
    proof
        have walk c 10000 == 10000

# A lemma's conclusion at its arguments, as the lemma states it.
lemma walk_n c n : c~Int, n~Nat
    ensures walk c n == n
    proof
        if n == 0 then auto else have walk_n c (n - 1)

lemma by_lemma c : c~Int, c > 0
    ensures guarded c 10000 == Some 10000
    proof
        have walk_n c 10000
