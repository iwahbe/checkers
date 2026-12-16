# `array.map` calls its function only with elements of the array, so the
# function may assume `contains xs x`, as `list.map`'s does.
module array_map_contains

import std.collection.array

fn member xs x -> r : xs~Array Int, x~Int, contains xs x, r~Int
    x

fn copy xs -> r : xs~Array Int, r~Array Int
    array.map (\x -> member xs x) xs
