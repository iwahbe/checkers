# The `help:` for comparing with `None` where neither `is_some` nor
# `std.core` is imported: by its full name.
module eq_none_not_imported

record Handler
    run~(Int -> Int)

fn ne h -> r : h~Option Handler, r~Bool
    h != None

fn eq h -> r : h~Option Handler, r~Bool
    h == None
