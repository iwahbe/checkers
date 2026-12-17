# The `help:` for comparing with `None` where `is_some` isn't imported:
# where it comes from.
module eq_none_not_imported

record Handler
    run~(Int -> Int)

fn ne h -> r : h~Option Handler, r~Bool
    h != None

fn eq h -> r : h~Option Handler, r~Bool
    h == None
