module known_const_imported

# The prover is given the value of another module's constant, known at
# compile time, as the fact `limits.LIMIT == 256`, though it can't see the
# constant's definition: `a` is below `limits.LIMIT`, so it is a `U8`.

import known.limits

fn by_const a -> r : a~Nat, a < limits.LIMIT, r~U8
    a
