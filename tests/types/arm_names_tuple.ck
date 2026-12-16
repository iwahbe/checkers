module arm_names_tuple

# `Same`'s predicate takes a tuple of three apart and calls `walk` on its
# parts: the call and the arm are shown with the names the pattern gives
# them, the tuple flat.
type Same p = k~Nat, match p
    (y, _, rest) -> walk y rest p == k

fn walk n xs p -> r : n~Nat, xs~List Nat, p~(Nat, Nat, List Nat), r~Nat, r == 0
    decreasing n
    let z = 0
    have z~Same p
    z
