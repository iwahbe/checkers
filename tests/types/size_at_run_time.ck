module size_at_run_time

# The structural `size` is never computed when the program runs: a
# function whose code uses it, directly or through another, is for proofs,
# and code that runs can't use it.
fn weight xs -> r : xs~List Int, r~Nat
    size xs

fn total xs -> r : xs~List Int, r~Nat
    weight xs + 1

check total [1, 2] > 0
check size [1] > 0
