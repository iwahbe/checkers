module array_inputs

# Arrays inside other types as a test's inputs.

import std.collection.array (Array)
import std.seq (len)

test option_array x -> ok : x~Option (Array Int), ok~Bool, ok
    match x
        None    -> True
        Some xs -> len xs >= 0

test arrays xs ys -> ok : xs~Array Int, ys~List (Array Bool), ok~Bool, ok
    len xs + len ys >= 0
