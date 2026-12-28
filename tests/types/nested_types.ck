module nested_types

enum Nest a
    End
    More head next : head~a, next~Nest (List a)

# Refinements of the type argument reach every level.
fn levels c -> r : c~Nest Nat, r~Bool, r
    match c
        More x (More (Cons y _) (More (Cons (Cons z _) _) _)) -> x >= 0 and y >= 0 and z >= 0
        _                                                     -> True

fn any c d -> r : c~Nest a, d~Nest a, r~Bool, r, Eq a
    match c == d
        True  -> True
        False -> c != d

record Held a
    nest~Nest a
    size~Nat

fn held h -> r : h~Held Nat, r~Bool, r
    match h.nest
        More x _ -> x + h.size >= 0
        End      -> True
