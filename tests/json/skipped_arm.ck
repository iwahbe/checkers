module skipped_arm

fn skips b k -> r : b~Bool, k~own (Unit -> Int), r~Int
    if b then k () else 0
