module unroll_through_apply

# The copy of `apply` made for a known function (`\m -> count (n - 1) m + n`)
# is called with the variable it captures, `n`, known: that value is known
# in the copy, and smaller at each step (3, 2, 1), so the recursion through
# `apply`'s copies ends, and `count 3 x`, which steps once per call, unrolls
# (SPEC §8.9).

fn apply f x -> y : f~(Int -> Int), x~Int, y~Int
    let a = f x
    let b = a * a + x * a + a - x * x
    let c = b * b + a * b + b - a * a
    c * c + b * c + c - b * b

fn count n x -> y : n~Nat, x~Int, y~Int
    decreasing n
    if n == 0 then x else apply (\m -> count (n - 1) m + n) x

fn three x -> y : x~Int, y~Int
    count 3 x
