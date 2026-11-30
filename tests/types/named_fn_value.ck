module named_fn_value

# A named function used as a value, not applied (an `if`'s branch, a field),
# is a function value to the prover: a call of it has the function's
# postcondition, where its precondition holds.

import named_fn_value.lib (small, big, above, half)

fn by_let c x -> r : c~Bool, x~Int, r~Int, r > 20
    let f = if c then big else big
    f x

fn direct c x -> r : c~Bool, x~Int, r~Int, r < 10 or r > 20
    (if c then small else big) x

fn with_param c f x -> r : c~Bool, f~(y~Int -> s~Int, s > 20), x~Int, r~Int, r > 20
    (if c then f else big) x

# E0450: `small x` where `c` is true.
fn either c x -> r : c~Bool, x~Int, r~Int, r > 20
    (if c then small else big) x

# A partial application, with what it was given.
fn given_some c k j x -> r : c~Bool, k~Int, j~Int, k < j, x~Int, r~Int, r > k
    (if c then above k else above j) x

# Where the precondition holds.
fn guarded c x -> r : c~Bool, x~Int, x > 0, r~Int, r < x
    (if c then half else half) x

record Box
    f~(x~Int -> Int)

fn by_field c x -> r : c~Bool, x~Int, r~Int, r > 20
    let b = Box (if c then big else big)
    b.f x
