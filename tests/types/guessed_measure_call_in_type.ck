module guessed_measure_call_in_type

fn up n i -> r : n~Nat, i~Nat, r~Nat, r > i
    if i < n
        let y = up n (i + 1)
        have i~(k~Nat, k == up n i)
        i
    else
        i + 1

fn count n i -> r : n~Nat, i~Nat, r~Nat
    if i < n
        let j = i + 1
        have j~(k~Nat, k <= count n j + j)
        count n j
    else
        0
