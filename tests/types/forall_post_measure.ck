# A `forall` in a postcondition applies the result to its `j`, which is no
# argument of the recursive call: `n` still gets smaller.
module forall_post_measure

fn down n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, holds (r j)
    if n == 0
        \x -> 0
    else
        down (n - 1)

# Each other.
fn even n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, holds (r j)
    if n == 0
        \x -> 0
    else
        odd (n - 1)

fn odd n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, holds (r j)
    if n == 0
        \x -> 0
    else
        even (n - 1)

fn holds n -> r : n~Nat, r~Bool
    True
