# The `help:` for comparing with `None` where `std.core` is imported but
# not `is_some`: through the name it is imported as.
module eq_none_alias

import std.core as c

record Handler
    run~(Int -> Int)

fn ne h -> r : h~Option Handler, r~Bool
    h != None

fn eq h -> r : h~Option Handler, r~Bool
    h == None
