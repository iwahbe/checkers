module measure_call_in_condition_match

fn first_below n xs -> b : n~Nat, xs~List Nat, b~Bool
    match xs
        []     -> True
        y :: _ -> y < n

# `Heads`'s predicate calls `smaller` on the list's head, which
# `first_below n xs` keeps below `n`.
type Heads xs = k~Nat, match xs
    []        -> True
    y :: rest -> smaller y rest == k

fn smaller n xs -> r : n~Nat, xs~List Nat, r~Nat, r == 0
    decreasing n
    let z = 0
    if first_below n xs
        have z~Heads xs
        z
    else
        0

# `Same`'s predicate calls `walk` on the list's head, which may be `n`.
type Same xs = k~Nat, match xs
    []        -> True
    y :: rest -> walk y rest == k

fn walk n xs -> r : n~Nat, xs~List Nat, r~Nat, r == 0
    decreasing n
    let z = 0
    have z~Same xs
    z
