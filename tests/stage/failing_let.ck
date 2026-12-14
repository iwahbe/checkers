module failing_let

# A `let` whose value is a call that fails when compiling stays a `let`,
# computed where it is written: not put in at its uses, and kept when it has
# none.

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Int, b~Int, 1 <= b, r~Int
    a / b

fn scale n x -> y : n~comptime Nat, x~Int, y~Int
    x * n

fn used x -> r : x~Int, r~(Unit -> Int)
    have positive 0
    let q = quot 7 0
    \_ -> scale 2 x + q

fn unused x -> r : x~Int, r~Int
    have positive 0
    let q = quot 7 0
    scale 2 x
