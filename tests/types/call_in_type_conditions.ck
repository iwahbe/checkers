module call_in_type_conditions

record Same n : n~Nat
    k~Nat, k == by_invariant n

fn holds n s -> b : n~Nat, s~Same n, b~Bool
    True

fn by_invariant n -> r : n~Nat, r~Nat, r > n
    have holds n (Same n)
    n

record Pair n k : n~Nat, k~Nat, k == by_condition n
    v~Nat

fn by_condition n -> r : n~Nat, r~Nat, r > n
    decreasing n
    let xs = []
    have xs~List (Pair n n)
    n
