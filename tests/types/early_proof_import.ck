module early_proof_import

# A syntax error in an import list is the only error: the rest is checked.

import std.string (,)

fn five x -> r : x~Int, r~Int, r == 5
    5

fn uses x -> r : x~Int, x == five 1, r~Int
    x
