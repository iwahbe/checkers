# Functions whose bodies only this module sees: importers know their
# postconditions.
module partial_arith.lib

export fn above k x -> r : k~Int, x~Int, r~Int, r > k
    k + 1

export fn over g k x -> r : g~(y~Int -> Int), k~Int, x~Int, r~Int, r > k
    k + 1

export fn apply g x -> r : g~(y~Int -> Int), x~Int, r~Int, r == g x
    g x
