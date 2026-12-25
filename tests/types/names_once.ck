module names_once

import std.seq (len, len)

# Names that may be given again: `_`, each alternative's variables, one
# name's several typings, and a name in an inner scope, which hides the outer.

record Field a
    a~a

type Below n = n~Int, n < 10

fn unnamed _ _ -> r : _~Int, r~Int
    let (_, _) = (1, 2)
    (\_ _ -> 1) 2 3

fn alternatives p -> r : p~(Int, Int), r~Int
    match p
        (x, 1) | (1, x) -> x
        _               -> 0

fn typings x -> r : x~Int, x~Nat, r~Int
    x

fn scopes x -> r : x~Option Int, r~Int
    let x = x
    let f = \x -> (\x -> x + 1) x
    match x
        Some x -> f x
        None   -> 0

fn listed xs -> n : xs~List Int, n~Nat
    len xs
