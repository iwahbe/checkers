module places_apart

# Two places more than a line apart: the lines between them are elided.
fn skips n k -> r : n~Nat, k~own (Unit -> Int), r~Int
    match n
        0 -> k ()
        1 -> k ()
        2 -> k ()
        _ -> 0
