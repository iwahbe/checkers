module measure_call_in_condition_lambda

import std.collection.list

fn every n xs -> r : n~Nat, xs~List Nat, r~Bool, list.all (\x -> walk x xs == n) xs
    True

fn walk n xs -> r : n~Nat, xs~List Nat, r~Nat
    decreasing n
    have every n xs
    n
