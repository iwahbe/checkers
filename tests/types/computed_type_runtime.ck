module computed_type_runtime

# A type computed from a value only known when the program runs is outside
# what the prover handles: its values have no sort.

import std.collection.array

fn pick b -> t : b~Bool, t~Type
    if b then U8 else Int

fn first xs i -> r : xs~Array a, i~Nat, i <= len xs, r~Nat
    i

fn thrice b x -> r : b~Bool, x~pick b, r~Array (pick b)
    array.repeat 3 x

fn by_runtime b x -> r : b~Bool, x~pick b, r~Nat
    first (thrice b x) 0
