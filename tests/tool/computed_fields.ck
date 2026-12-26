# Inputs with a field whose type is computed from the type's parameter, or
# from an earlier field, or is a parameter applied.
module computed_fields

import std.seq (Seq)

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

# `n` numbers, as a tuple.
fn vector n -> r : n~Nat, r~Type
    if n == 0 then () else (Int, vector (n - 1))

record Vector
    n~Nat
    xs~vector n

# A number for each element that isn't 0.
fn others ns -> r : ns~List Nat, r~Type
    match ns
        []        -> Bool
        0 :: rest -> others rest
        _ :: rest -> (Int, others rest)

record Others
    ns~List Nat
    xs~others ns

record Chosen
    b~Bool
    x~(if b then Bool else Int)

# A class's type, at a known instance.
record First s : Seq s
    e~Seq.Elem s

test picked p -> ok : p~(Picked 1, Picked 2), ok~Bool, ok
    p == p

test applied p -> ok : p~Of List Int, ok~Bool, ok
    p == p

test bounded b -> ok : b~Bounded, ok~Bool, ok
    b == b

test grown g -> ok : g~Grow False Int, ok~Bool, ok
    True

test vector_of_three v -> ok : v~Vector, ok~Bool, ok
    v.n < 3

test others_of_three o -> ok : o~Others, ok~Bool, ok
    len o.ns < 3

test chosen c -> ok : c~Chosen, ok~Bool, ok
    match c
        Chosen False x -> x < 5
        _              -> True

test class_type f -> ok : f~First (List Int), ok~Bool, ok
    f.e < 3
