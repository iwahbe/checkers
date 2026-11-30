module measure_call_in_type

fn by_have n -> r : n~Nat, r~Nat, r > n
    decreasing n
    have n~(k~Nat, k == by_have n)
    n

fn smaller n -> r : n~Nat, r~Nat
    decreasing n
    if n == 0
        0
    else
        let m = n - 1
        have m~(k~Nat, k <= smaller m + m)
        n
