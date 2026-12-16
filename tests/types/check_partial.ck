module check_partial

import std.collection.list

# A `check` may not call `partial` code: it runs while compiling.
partial fn spin n -> r : n~Int, r~Int
    spin n

lemma spin_holds
    ensures spin 0 == 0

lemma list_map_spin
    ensures list.map spin [1] == [0]
