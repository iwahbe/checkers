# A sealed function's result of a type parameter is of the type argument
# the call gives it, refinement and all.
module sealed_generic

import sealed.generic (same, first, box, unbox)

type Digit = n~Nat, n < 10

fn by_param d -> r : d~Digit, r~Digit
    same d

fn by_refined_param ds -> r : ds~List Digit, ds != [], r~Digit
    first ds

fn by_abstract d -> r : d~Digit, r~Digit
    unbox (box d)

# No more than the type argument's refinement.
fn too_much d -> r : d~Digit, r~Nat, r < 5
    same d
