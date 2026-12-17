# `std.collection.list` says how long `xs ++ ys`, `reverse xs`, `map f xs` and
# `keys ps` are, and how long `drop` leaves a list.
module list_lengths

import std.collection.list

# The `i`-th element, which exists.
fn at xs i -> r : xs~List a, i~Nat, i < len xs, r~a
    match list.head (drop i xs)
        Some x -> x

fn by_append xs ys i -> r : xs~List a, ys~List a, i~Nat, i < len xs, r~a
    have list.len_append xs ys
    at (xs ++ ys) i

fn by_reverse xs i -> r : xs~List a, i~Nat, i < len xs, r~a
    at (list.reverse xs) i

fn by_map f xs i -> r : f~(a -> b), xs~List a, i~Nat, i < len xs, r~b
    have list.len_map f xs
    at (list.map f xs) i

# `map` gives its function only elements of the list; so does `length_map`.
fn element xs x -> r : xs~List a, x~a, contains xs x, r~a
    x

fn by_map_within xs i -> r : xs~List a, i~Nat, i < len xs, r~a
    have list.len_map (\x -> element xs x) xs
    at (list.map (\x -> element xs x) xs) i

fn by_keys ps i -> r : ps~List (k, v), i~Nat, i < len ps, r~k
    have list.len_keys ps
    at (list.keys ps) i

fn drop_all xs -> r : xs~List a, r~List a, len r == 0
    drop (len xs) xs
