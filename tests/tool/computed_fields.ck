# Inputs with a field whose type is computed from the type's parameter, or
# from an earlier field, or is a parameter applied.
module computed_fields

fn pick n -> r : n~Nat, r~Type
    if n == 2 then Bool else Int

record Picked n : n~Nat
    x~pick n

record Of f a : f~(Type -> Type), a~Type
    x~f a

record Below n : n~Nat
    x~Nat, x <= n

record Bounded
    limit~Nat
    below~List (Below limit)

# Holds itself at a larger argument only where `more` is `True`.
record Grow more a : more~Bool
    x~a
    next~(if more then Grow more (List a) else Int)

test picked p -> ok : p~(Picked 1, Picked 2), ok~Bool, ok
    p == p

test applied p -> ok : p~Of List Int, ok~Bool, ok
    p == p

test bounded b -> ok : b~Bounded, ok~Bool, ok
    b == b

test grown g -> ok : g~Grow False Int, ok~Bool, ok
    True
