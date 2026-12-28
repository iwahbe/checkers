module call_in_alias

type Same n = k~Nat, k == walk n

fn walk n -> r : n~Nat, r~Nat, r > n
    have n~Same n
    n

type Below n = k~Nat, n >= 1, k <= by_measure (n - 1) + n

fn by_measure n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0
        0
    else
        have n~Below n
        n
