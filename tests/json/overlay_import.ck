module overlay_import

import std.string

fn five x -> r : x~Int, r~Int, r == 5
    5

fn uses x -> r : x~Int, x == five 1, r~Int
    x
