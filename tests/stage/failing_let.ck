module failing_let

# A `let` whose value is a call that fails when compiling, used or not: an
# error at the operation that fails (SPEC §8.9), reported once.

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Int, b~Int, 1 <= b, r~Int
    a / b

fn scale n x -> y : n~Nat, x~Int, y~Int
    x * n

fn used x -> r : x~Int, r~(Unit -> Int)
    have positive 0
    let q = quot 7 0
    \_ -> scale 2 x + q

fn unused x -> r : x~Int, r~Int
    have positive 0
    let q = quot 7 0
    scale 2 x
