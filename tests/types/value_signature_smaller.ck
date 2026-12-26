module value_signature_smaller

# What a function used as a value is called with is known by its own
# preconditions, by the type it is given to, and by what calls it only with
# parts.
import std.collection.list

fn upto k f -> r : k~Nat, f~(m~Nat -> Int, m < k), r~Int
    if k == 0 then 0 else f (k - 1)

fn by_type n -> r : n~Nat, r~Int
    decreasing n
    upto n any

fn any m -> r : m~Nat, r~Int, by_type m == by_type m
    0

fn by_precondition n -> r : n~Nat, r~Int
    decreasing n
    let f = below n
    0

fn below n m -> r : n~Nat, m~Nat, m < n, r~Int, by_precondition m == by_precondition m
    0

enum Tree
    Many kids : kids~List Tree

fn by_part t -> r : t~Tree, r~Nat
    match t
        Many kids -> len (list.map part kids) + len (list.map (part_of 0) kids)

fn part t -> r : t~Tree, r~Nat, by_part t == by_part t
    0

fn part_of n t -> r : n~Int, t~Tree, r~Nat, by_part t == by_part t
    0
