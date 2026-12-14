module failing_comptime_arg

# A `comptime` argument whose computation fails when compiling: staging
# needs its value, so it is an error, with the runtime error.

lemma positive n : n~Int
    ensures 1 <= n
    proof
        admit

fn quot a b -> r : a~Nat, b~Nat, 1 <= b, r~Nat
    a / b

fn scale n x -> y : n~comptime Nat, x~Int, y~Int
    x * n

fn by_arg x -> r : x~Int, r~Int
    have positive 0
    scale (quot 7 0) x
