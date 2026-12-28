# An input has at most as many parts as its case's size, counted as `size`
# counts them. This seed's last case is made at 99, or at 100 after one that
# couldn't be made. What each input is compared with has 101 parts and no
# numbers, so only one of fewer parts is smaller.
module input_parts

import std.collection.array
import std.string (String)

enum Thing
    Nothing
    Number n : n~Int
    Text s   : s~String
    Pairs xs : xs~List (Int, Char, Bool)
    Cells xs : xs~Array (Option Thing)
    Nested t : t~Thing

fn filled n x -> r : n~Nat, x~a, r~List a
    if n == 0 then [] else x :: filled (n - 1) x

test things ts -> ok : ts~List Thing, ok~Bool, ok
    size ts < size (filled 101 Nothing)

test texts ss -> ok : ss~List String, ok~Bool, ok
    size ss < size (filled 101 "")

test numbers ns -> ok : ns~Array Int, ok~Bool, ok
    size ns < size (array.from (filled 101 0))

test tuples ts -> ok : ts~List (Option (Int, Bool, Int)), ok~Bool, ok
    size ts < size (filled 101 None)
