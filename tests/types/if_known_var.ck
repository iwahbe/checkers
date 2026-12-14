module if_known_var

# In each branch of `if b`, `b` is `True` or `False` for computing types,
# as in each arm of `match b`: a parameter's type computed from it, and
# the result's.

fn pick b -> t : b~Bool, t~Type
    if b then Int else String

fn by_if b x -> r : b~Bool, x~pick b, r~Int
    if b then x else 0

fn by_match b x -> r : b~Bool, x~pick b, r~Int
    match b
        True  -> x
        False -> 0

# The `else` branch too, and a use whose type is inferred.
fn by_else b x -> r : b~Bool, x~pick b, r~Int
    if b then x + 1 else len x

fn zero b -> r : b~Bool, r~pick b
    if b then 0 else ""
