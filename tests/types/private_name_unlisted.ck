# A private name used without its module's name and not imported by name
# (E0204): it says which imported module declares it, in this package and in
# the standard library.
module private_name_unlisted

import private.shapes (area)
import std.collection.list (sort)

fn in_this_package -> r : r~Int
    perimeter 2 3

fn in_std -> r : r~List Int
    reverse_onto [1] []
