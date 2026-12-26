# An array given for one of a wider element type is one: what the calls in
# the function's body promise is known of it.
module argument_widened

import std.collection.array

fn bytes n -> r : n~Nat, r~Bytes, len r == n
    array.repeat n 7

fn whole xs -> r : xs~Array U32, r~Array U32
    array.slice xs 0 (len xs)

lemma as_long n : n~Nat
    ensures len (whole (bytes n)) == n
