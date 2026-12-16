module join_any_seq

# `string.join` takes the strings of any sequence, not only a list's.

import std.collection.array
import std.collection.list
import std.string

lemma string_join
    ensures string.join ", " ["a", "b", "c"] == "a, b, c"
lemma string_join_array
    ensures string.join ", " (array.from ["a", "b"]) == "a, b"
lemma string_join_split
    ensures string.join "/" (split (\c -> c == c' ') "x y") == "x/y"
lemma string_join_array_from
    ensures string.join "-" (array.from (the (List String) [])) == ""
