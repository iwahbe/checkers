module check_partial

import std.collection.list

# A `check` may not call `partial` code: it runs while compiling.
partial fn spin n -> r : n~Int, r~Int
    spin n

check spin 0 == 0

check list.map spin [1] == [0]
