module value_signature_proof

# The postcondition of a function passed on, and the function's own, each
# proved by the other: `False`.
fn apply f n -> r : f~(Int -> Int), n~Int, r~Int
    f n

fn bare n -> r : n~Int, r~Int
    apply via n

fn via n -> r : n~Int, r~Int, r == bare n + 1
    n

lemma absurd x : x~Int
    ensures False
    proof
        have via 0 == bare 0 + 1
        auto
