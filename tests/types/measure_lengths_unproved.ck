# A call between measures of different lengths that isn't smaller: the error
# gives both, and how they compare.
module measure_lengths_unproved

# The callee has more parts, so the parts both have must get smaller.
fn fewer n -> r : n~Nat, r~Nat
    decreasing n
    more n 0    # error E0450

fn more n m -> r : n~Nat, m~Nat, r~Nat
    decreasing (n, m)
    if m == 0 then fewer n else more n (m - 1)

# The callee has fewer parts, but the part both have may grow.
fn long n m -> r : n~Nat, m~Nat, r~Nat
    decreasing (n, m)
    short (n + 1)    # error E0450

fn short x -> r : x~Nat, r~Nat
    decreasing x
    if x == 0 then 0 else long (x - 1) 0

# A lemma, whose own `let` the other's measure names.
lemma up n : n~Nat
    ensures n + 0 == n
    proof
        decreasing n
        have down n    # error E0450

lemma down n : n~Nat
    let twice = 2 * n
    ensures n + 0 == n
    proof
        decreasing (n, twice)
        if n == 0 then auto else have up (n - 1)
