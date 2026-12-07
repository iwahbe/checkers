module eq_ghost_field

# A ghost field isn't kept when the program runs, so `==` there can't
# compare it, while a proof would: comparing a value with one is an error,
# however deep it is, and through a type parameter too. In a proof `==`
# compares it.

record Tagged
    x~Int
    tag~ghost Int

fn same a b -> r : a~Tagged, b~Tagged, r~Bool
    a == b

fn differ a b -> r : a~Tagged, b~Tagged, r~Bool
    a != b

fn in_option a b -> r : a~Option Tagged, b~Option Tagged, r~Bool
    a == b

enum Shape
    Dot
    Line n : n~ghost Nat

fn in_list a b -> r : a~List (Int, Shape), b~List (Int, Shape), r~Bool
    a == b

fn eq a b -> r : Eq t, a~t, b~t, r~Bool
    a == b

fn by_param a b -> r : a~Tagged, b~Tagged, r~Bool
    eq a b

check Tagged 1 2 == Tagged 1 3

fn the_x a b -> r : a~Tagged, b~Tagged, r~Bool
    a.x == b.x

lemma ghost_differs
    ensures Tagged 1 2 != Tagged 1 3
    proof
        auto

fn kept a -> r : a~Tagged, r~Tagged, r == a
    a

# A field holding a type isn't compared by the prover either.
record Typed
    t~ghost Type
    n~Int

fn same_typed a b -> r : a~Typed, b~Typed, r~Bool
    a == b

# An auto-bound field (`m`) is ghost too.
record Sized n : n~Nat
    v~Int

record Holder
    s~Sized m

fn same_holder a b -> r : a~Holder, b~Holder, r~Bool
    a == b
