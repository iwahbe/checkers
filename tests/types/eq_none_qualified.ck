# The `help:` for comparing with `None` where `std.core` is imported but
# not `is_some`: through the module's name.
module eq_none_qualified

import std.core

record Handler
    run~(Int -> Int)

fn ne h -> r : h~Option Handler, r~Bool
    h != None

fn eq h -> r : h~Option Handler, r~Bool
    h == None
