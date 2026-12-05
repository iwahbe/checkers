module applied_if_of_lambdas

# An `if` or `match` choosing between lambdas, applied: each arm's lambda
# applied to the arguments, as a lambda applied where it is written.

fn by_if c x -> r : c~Bool, x~Int, r~Int, r > x
    (if c then \y -> y + 1 else \y -> y + 2) x

fn by_match o x -> r : o~Option Int, x~Int, r~Int, r > x
    let f = match o
        Some _ -> \y -> y + 1
        None   -> \y -> y + 2
    f x

fn by_field o x -> r : o~Option Nat, x~Nat, r~Int, r >= x
    let f = match o
        Some n -> \y -> y + n
        None   -> \y -> y
    f x

fn by_let c x -> r : c~Bool, x~Int, r~Int, r > x
    let g = \y -> y + 1
    (if c then g else \y -> y + 2) x

fn two_args c x -> r : c~Bool, x~Int, r~Int, r > x
    (if c then \a b -> a + b else \a b -> a + b + 1) x 1

# E0450: `x` where `c` is false.
fn wrong c x -> r : c~Bool, x~Int, r~Int, r > x
    (if c then \y -> y + 1 else \y -> y) x
