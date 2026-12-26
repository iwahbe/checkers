module join_any_seq

# `string.join` takes the strings of any sequence, not only a list's.

import std.collection.array
import std.collection.list
import std.string

lemma join_list
    ensures string.join ", " ["a", "b", "c"] == "a, b, c"
lemma join_array
    ensures string.join ", " (array.from ["a", "b"]) == "a, b"
lemma join_split_strings
    ensures string.join "/" (split (\c -> c == c' ') "x y") == "x/y"
lemma join_empty_array
    ensures string.join "-" (array.from (the (List String) [])) == ""
