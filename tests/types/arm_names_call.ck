module arm_names_call

# `Same`'s predicate calls `walk` on the fields of a list's `::` arm: the
# call and the arm are shown with the names the arm gives them.
type Same xs = k~Nat, match xs
    []        -> True
    y :: rest -> walk y rest == k

fn walk n xs -> r : n~Nat, xs~List Nat, r~Nat, r == 0
    decreasing n
    let z = 0
    have z~Same xs
    z
