# Functions whose bodies only this module sees: importers know their
# postconditions.
module named_fn_value.lib

export fn small x -> r : x~Int, r~Int, r < 10
    0

export fn big x -> r : x~Int, r~Int, r > 20
    30

export fn above k x -> r : k~Int, x~Int, r~Int, r > k
    k + 1

export fn half x -> r : x~Int, x > 0, r~Int, r < x
    x / 2
