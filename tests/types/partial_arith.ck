module partial_arith

# A partial application used as a value has its postcondition at whatever
# it was given: arithmetic, a lambda, a call.

import partial_arith.lib (above, over, apply)

fn by_sum c k x -> r : c~Bool, k~Int, x~Int, r~Int, r > k
    (if c then above k else above (k + 1)) x

fn by_lambda c k x -> r : c~Bool, k~Int, x~Int, r~Int, r > k
    (if c then over (\y -> y + k) k else over (\y -> y) k) x

fn by_call c k x -> r : c~Bool, k~Int, x~Int, r~Int, r > k
    (if c then above (above k k) else above k) x

# A lambda's call given arithmetic on the lambda's parameter.
fn by_param x -> r : x~Int, r~Int, r > x + 1
    apply (\y -> above (y + 1) y) x
