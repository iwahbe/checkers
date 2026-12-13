module if_known_call

# A call as the condition: in each branch its value is `True` or `False`
# for computing types, as a variable's is.

fn pick b -> t : b~Bool, t~Type
    if b then Int else String

fn positive n -> r : n~Int, r~Bool
    n > 0

fn by_call n x -> r : n~Int, x~pick (positive n), r~Int
    if positive n then x else 0

fn by_match n x -> r : n~Int, x~pick (positive n), r~Int
    match positive n
        True  -> x
        False -> len x

# Only the condition's value: in the `then` branch of `if a and b`, `a`
# isn't known to be `True` for computing types.
fn by_and a b x -> r : a~Bool, b~Bool, x~pick a, r~Int
    if a and b then x else 0
