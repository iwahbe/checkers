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

# What the condition's value says of its parts: in the `then` branch of
# `if a and b`, `a` and `b` are `True`; in the `else` branch of `if a or b`
# both are `False`; `not a` is `True` where `a` is `False`.
fn by_and a b x -> r : a~Bool, b~Bool, x~pick a, r~Int
    if a and b then x else 0

fn by_or a b x -> r : a~Bool, b~Bool, x~pick b, r~String
    if a or b then "" else x

fn by_not a x -> r : a~Bool, x~pick a, r~String
    if not a then x else ""

fn nested a b c x y -> r : a~Bool, b~Bool, c~Bool, x~pick c, y~pick b, r~(Int, String)
    if a and (b and c) then (x, "") else (if (a or b) or c then (0, "") else (0, y))
