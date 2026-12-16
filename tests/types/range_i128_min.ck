# Arithmetic whose result is the least 128-bit integer: its range is that
# one value, and the value is right.
module range_i128_min

import std.string (debug)

export fn low -> r : r~Int
    -170141183460469231731687303715884105727 - 1

lemma low_holds
    ensures low < 0
lemma low_2
    ensures low + 1 == -170141183460469231731687303715884105727
lemma debug_low
    ensures debug low == "-170141183460469231731687303715884105728"
