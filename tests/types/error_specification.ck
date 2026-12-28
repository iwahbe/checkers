module error_specification

# What relies on a function's specification that mentions a declaration with
# an error is set aside; what doesn't is proved.

fn mistyped x -> r : x~Int, r~Int
    "text"

fn specified x -> r : x~Int, r~Int, r > mistyped x
    x

fn relies x -> r : x~Int, r~Int, r > 0
    specified x

fn unproved x -> r : x~Int, r~Int, r > 0
    x
