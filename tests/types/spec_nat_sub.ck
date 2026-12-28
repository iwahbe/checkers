module spec_nat_sub

# `Nat` subtraction in a lemma's statement must not go below zero, as in a
# body: at `n = 0` this statement could not run.
lemma unguarded n : n~Nat
    ensures n - 2 + 2 == n

# A precondition before it makes it hold.
lemma guarded n : n~Nat, n >= 2
    ensures n - 2 + 2 == n

# So does a lemma's `let`.
lemma by_let n : n~Nat
    let m = n - 2
    ensures m + 2 == n
