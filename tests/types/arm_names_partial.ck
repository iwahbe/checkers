module arm_names_partial

# An arm that names only the field the call uses.
type Heads xs = k~Nat, match xs
    []     -> True
    y :: _ -> walk y [] == k

fn walk n xs -> r : n~Nat, xs~List Nat, r~Nat, r == 0
    decreasing n
    let z = 0
    have z~Heads xs
    z
