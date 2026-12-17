# A test states what it checks (§17.1): a postcondition, or a refinement
# of its result's type, or of what its action gives. None is proved.
module test_postcondition

import std.terminal (Term)
import std.io (Io)
import std.collection.map (Map)
import std.collection.map

test says_nothing x -> r : x~Int, r~Int
    x

test action_says_nothing t -> r : t~Term, r~Io Bool
    pure True

test by_type x -> r : x~Int, r~Nat
    x

test by_action t -> r : t~Term, r~Io (n~Nat, n > 10)
    pure 0

test by_predicate x -> r : x~Int, r~Int, r > x
    x

test nested xs -> r : xs~List Int, r~List Nat
    xs

test in_function x -> r : x~Int, r~(Int -> Nat)
    \y -> 0

test in_abstract x -> r : x~Int, r~Map Int Nat
    map.empty
