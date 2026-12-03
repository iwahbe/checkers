module skipped_arms

# Each arm that doesn't call `k` is shown: a literal's and `_`'s too.
fn skips n k -> r : n~Nat, k~own (Unit -> Int), r~Int
    match n
        0 -> 0
        1 -> k ()
        _ -> 2
