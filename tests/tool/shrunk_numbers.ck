module shrunk_numbers

import std.core (Bool, Int)
import std.collection.list (List)
import std.collection.list

# A number that fails from some value on is shrunk to that value, however far
# from 0 it is and however it was made.

test from_thousands x -> ok : x~Int, ok~Bool, ok
    x < 100000

test from_billions x -> ok : x~Int, ok~Bool, ok
    x < 1000000000000

test from_width x -> ok : x~Int, ok~Bool, ok
    x < 4294967296

test negative x -> ok : x~Int, ok~Bool, ok
    x > -100000

test above_bound x -> ok : x~Int, x >= 1000, ok~Bool, ok
    x < 100000

test below_bound x -> ok : x~Int, x <= -1000, ok~Bool, ok
    x > -100000

test between x -> ok : x~Int, -1000000 <= x, x <= 1000000, ok~Bool, ok
    x < 5000

test in_lists xss -> ok : xss~List (List Int), ok~Bool, ok
    not (list.any (\xs -> list.any (\x -> x >= 100000) xs) xss)

# Where only some of the larger numbers fail, it is shrunk past those that don't.
test every_third x -> ok : x~Int, ok~Bool, ok
    x < 100000 or x % 3 != 0
