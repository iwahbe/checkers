module gain_specification

# A refinement inside a type is checked in a specification as in a body.

type Pos = n~Int, n > 0
type Big = n~Int, n > 1

record Cell a : a~Type
    val~a
    set~(a -> a)

fn first_big xs -> r : xs~List Big, r~Bool, xs == [] or r
    match xs
        x :: _ -> x > 1
        []     -> False

lemma narrower xs : xs~List Pos
    ensures xs == [] or first_big xs

fn natural c -> r : c~Cell Nat, r~Bool, r
    c.val >= 0

lemma invariant c : c~Cell Int
    ensures natural c

fn at_least p -> r : p~((n~Nat -> r~Int, r >= 0 - n), (n~Int -> r~Int, r >= 0 - n)), r~Bool, r
    match p
        (_, g) -> g (-5) >= 5

# The two functions' results need the same, of different parameters.
lemma alike p : p~((n~Nat -> r~Nat), (n~Int -> r~Nat))
    ensures at_least p
