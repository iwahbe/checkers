module failing_known_arg

# A known argument whose computation fails when compiling, possible only
# in a program that relies on an `admit` (SPEC §8.9): an error at the
# operation that fails, with its runtime error.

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
