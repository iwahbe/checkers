module arm_names_clash

# The arm's `y` is not the parameter `y`: the two are told apart.
type Same xs = k~Nat, match xs
    []        -> True
    y :: rest -> walk y rest == k

fn walk y xs -> r : y~Nat, xs~List Nat, r~Nat, r == 0
    decreasing y
    let z = 0
    have z~Same xs
    z
