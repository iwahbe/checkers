module fn_names_differ

# Two different lambdas whose texts hash alike in 32 bits are two functions
# to the prover, not one.

import std.collection.list (map)

fn first xs -> r : xs~List Int, r~Int
    match xs
        []     -> 0
        x :: _ -> x

fn both y -> r : y~Int, r~Bool, r
    first (map (\x -> x + 20031) [y]) == y + 20031 and first (map (\x -> x + 127220) [y]) == y + 127220
