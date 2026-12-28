module gain_refused

# A refinement inside a type isn't gained where some value of the type
# doesn't have it, whatever is known of the values this one holds.

import std.collection.list

export abstract record Sink -t : t~Type
    take~(t -> Bool)

export record Box a : a~Type
    val~a

export fn by_elements xs -> r : xs~List Int, list.all (\x -> x >= 0) xs, r~List Nat
    xs

export fn by_field b -> r : b~Box Int, b.val >= 0, r~Box Nat
    b

export fn nested xs -> r : xs~List (Option (Int, Bool)), r~List (Option (Nat, Bool))
    xs

export fn twice p -> r : p~(Int, Int), r~(Nat, Nat)
    p

export fn result f -> r : f~(n~Int -> Int), r~(n~Int -> r~Int, r >= n)
    f

export fn functions fs -> r : fs~List (Nat -> Int), r~List (Int -> Int)
    fs

export fn taken s -> r : s~Sink Nat, r~Sink Int
    s
