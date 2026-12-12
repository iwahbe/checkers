module sealed_dom_rec

import sealed_dom_rec.other

# A recursive function passes a function value on to a function sealed in
# another module: in the recursive definition, the argument is restricted
# to its domain, `List Nat`, with the domain's membership predicate.

fn walk dom t -> r : dom~(List Nat -> Nat), t~List Nat, r~Nat
    match t
        []        -> 0
        s :: rest -> other.pick dom s + walk dom rest

lemma walk_one dom s : dom~(List Nat -> Nat), s~Nat
    ensures walk dom [s] == other.pick dom s
