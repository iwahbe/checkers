module unroll_through_apply

# The copy of `apply` made for a known function (`\m -> count (n - 1) m + n`,
# which captures `n`) is called with `n` known: it runs its code in place,
# so `n - 1` reaches the calls of `count` in it, and `count 3 x` unrolls by
# `decreasing n` (SPEC §8.9).

fn apply f x -> y : f~(Int -> Int), x~Int, y~Int
    let a = f x
    let b = f (x + 1)
    let c = f (x + 2)
    a * b + b * c + c * a

fn count n x -> y : n~Nat, x~Int, y~Int
    decreasing n
    if n == 0 then x else apply (\m -> count (n - 1) m + n) x

fn three x -> y : x~Int, y~Int
    count 3 x
