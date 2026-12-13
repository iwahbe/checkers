module failing_known_arg

# A known argument whose computation fails when compiling, possible only
# in a program that relies on an `admit` (SPEC §8.9): it isn't known, so it
# is left to run, where it fails as written.

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Nat, b~Nat, 1 <= b, r~Nat
    a / b

fn scale n x -> y : n~Nat, x~Int, y~Int
    x * n

fn by_arg x -> r : x~Int, r~Int
    have positive 0
    scale (quot 7 0) x
