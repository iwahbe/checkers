module call_in_callee_signature

fn same n -> r : n~Nat, r~Nat, r == walk n
    n

fn walk n -> r : n~Nat, r~Nat, r > n
    have same n == n
    n

fn zero n -> r : n~Nat, n > 0, r~Nat, r == by_measure (n - 1)
    0

fn by_measure n -> r : n~Nat, r~Nat, r == 0
    decreasing n
    if n == 0 then 0 else zero n
