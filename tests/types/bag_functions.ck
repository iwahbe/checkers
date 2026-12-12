module bag_functions

import std.bag
import std.collection.list
import std.bag (Bag)

# A bag counts its elements with `==`, which can't compare functions.

fn made f -> b : f~(Int -> Int), b~Bag (Int -> Int)
    list.bag [f]

fn counted f b -> n : f~(Int -> Int), b~Bag (Int -> Int), n~Nat
    bag.count f b

fn summed a b -> c : a~Bag (Int -> Int), b~Bag (Int -> Int), c~Bag (Int -> Int)
    bag.sum a b

# Through a generic function.
fn twice x -> b : Eq a, x~a, b~Bag a
    list.bag [x, x]

fn passed f -> b : f~(Int -> Int), b~Bag (Int -> Int)
    twice f
