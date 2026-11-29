# Functions that call each other share one measure, so their measures must
# have the same number of parts: measures of different lengths can't be
# compared, and a group with them is an error.
module measure_lengths

fn one n -> r : n~Nat, r~Nat
    decreasing n
    two n 0

fn two n m -> r : n~Nat, m~Nat, r~Nat
    decreasing (n, m)
    1 + one n

# Lemmas that use each other the same way.
lemma up n : n~Nat
    ensures n + 0 == n
    proof
        decreasing (n, 1)
        if n == 0 then auto else have down (n - 1)

lemma down n : n~Nat
    ensures n + 0 == n
    proof
        decreasing n
        have up n

