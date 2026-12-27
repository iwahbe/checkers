# Bytes given for an array of a wider element type, alone or in a pair or a
# list: what the calls in the function's body promise holds of them.
module argument_widened

import std.collection.array

fn bytes n -> r : n~Nat, r~Bytes, len r == n
    array.repeat n 7

fn alone xs -> r : xs~Array U32, r~Array U32
    array.slice xs 0 (len xs)

fn in_pair p -> r : p~(Array U32, Int), r~Int
    let (xs, _) = p
    len (array.slice xs 0 (len xs))

fn in_list l -> r : l~List (Array U32), r~Int
    match l
        xs :: _ -> len (array.slice xs 0 (len xs))
        []      -> 0

lemma given_alone n : n~Nat
    ensures len (alone (bytes n)) == n

lemma given_in_pair n : n~Nat
    ensures in_pair (bytes n, 1) == n

lemma given_in_list n : n~Nat
    ensures in_list [bytes n] == n
