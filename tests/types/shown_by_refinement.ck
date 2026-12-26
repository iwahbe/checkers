module shown_by_refinement

# `debug` doesn't tell a type from an equal one: that two functions show an
# array alike is proved, and that they show one differently is false.

import std.string (debug)

type Small = n~Int, 0 <= n, n < 256

fn at_small xs -> r : xs~Array Small, r~String
    debug xs

lemma alike xs : xs~Bytes
    ensures at_small xs == debug xs

lemma differ
    ensures at_small b"a" != debug b"a"

# The sides of a false lemma are shown the same way.
lemma sides
    ensures b"a" == b"b"
