# Numbers deep inside an input are small in some cases and large in others:
# each test fails on one it says there is none of. The large ones are even
# so that shrinking them ends soon.
module deep_numbers

import std.collection.list

record Tree
    value~Int
    kids~List Tree

fn small x -> r : x~Int, r~Bool
    0 < x and x < 10

fn large x -> r : x~Int, r~Bool
    x > 4294967296 and x % 2 == 0

fn any_in p xss -> r : p~(Int -> Bool), xss~List (List Int), r~Bool
    list.any (list.any p) xss

# Whether `p` holds of a value at least `depth` below the root.
fn any_below p depth t -> r : p~(Int -> Bool), depth~Int, t~Tree, r~Bool
    match t
        Tree value kids -> depth <= 0 and p value or any_kid p (depth - 1) kids

fn any_kid p depth ts -> r : p~(Int -> Bool), depth~Int, ts~List Tree, r~Bool
    match ts
        []        -> False
        t :: rest -> any_below p depth t or any_kid p depth rest

test small_in_lists xss -> ok : xss~List (List Int), ok~Bool, ok
    not (any_in small xss)

test large_in_lists xss -> ok : xss~List (List Int), ok~Bool, ok
    not (any_in large xss)

test small_in_tree t -> ok : t~Tree, ok~Bool, ok
    not (any_below small 3 t)

test large_in_tree t -> ok : t~Tree, ok~Bool, ok
    not (any_below large 3 t)
