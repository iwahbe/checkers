module value_signature_measure

# A function given to one that may call it with `k` itself.
fn upto k f -> r : k~Nat, f~(m~Nat -> Int, m <= k), r~Int
    f k

fn walk n -> r : n~Nat, r~Int
    decreasing n
    upto n any

fn any m -> r : m~Nat, r~Int, walk m == walk m
    0
