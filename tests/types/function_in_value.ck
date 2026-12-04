# A function held in a value is of its type, as a function parameter is:
# each application gives a value of the result type, and a refined
# function type's postcondition holds wherever its precondition does.
module function_in_value

record Box
    f~(Int -> Nat)

record Grows
    f~(x~Int -> r~Int, r > x)

record Curried
    f~(Int -> Int -> Nat)

lemma by_param f : f~(Int -> Nat)
    ensures f 3 >= 0

lemma by_forall
    ensures forall f : f~(Int -> Nat), f 3 >= 0

lemma by_field b : b~Box
    ensures b.f 3 >= 0

lemma by_option o : o~Option (Int -> Nat)
    ensures match o
        None   -> True
        Some f -> f 3 >= 0

lemma by_element fs : fs~List (Int -> Nat)
    ensures match fs
        []     -> True
        f :: _ -> f 3 >= 0

lemma by_refined g : g~Grows
    ensures g.f 3 > 3

lemma by_refined_element gs : gs~List (x~Int -> r~Int, r > x)
    ensures match gs
        []     -> True
        g :: _ -> g 3 > 3

lemma by_curried c : c~Curried
    ensures c.f 1 2 >= 0
