module shrinking_timeout

import std.core (Bool, True, False, Int)

partial fn forever x -> r : x~Int, r~Bool
    forever (x + 1)

# Fails from 2^31 on, and never ends on what shrinking tries below that: the
# input reported is one that failed.
test ends_nowhere x -> ok : x~Int, ok~Bool, ok
    if x >= 2147483648
        False
    else if x > 100000 and x < 2147483647
        forever x
    else
        True
