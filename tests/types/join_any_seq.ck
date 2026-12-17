module join_any_seq

# `string.join` takes the strings of any sequence, not only a list's.

import std.collection.array
import std.collection.list
import std.string

check string.join ", " ["a", "b", "c"] == "a, b, c"
check string.join ", " (array.from ["a", "b"]) == "a, b"
check string.join "/" (split (\c -> c == c' ') "x y") == "x/y"
check string.join "-" (array.from (the (List String) [])) == ""
