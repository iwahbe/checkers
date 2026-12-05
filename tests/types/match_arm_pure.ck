module match_arm_pure

# A `match` whose type is inferred, with arms that each bind a local and
# call a class's function: its instance is the one for the type the arms'
# join is given later.

fn by_let o -> r : o~Result Nat Nat, r~Option Unit
    let x = match o
        Ok a  -> pure ()
        Err b -> pure ()
    x
