module early_proof_error

# `five` is proved before the module's end, for the value `x == five 1` needs;
# the error elsewhere sets obligations aside after that.

fn broken -> r : r~Int
    nothing

fn five x -> r : x~Int, r~Int, r == 5
    5

fn uses x -> r : x~Int, x == five 1, r~Int
    x
