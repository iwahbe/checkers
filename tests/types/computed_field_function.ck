module computed_field_function

# A field whose computed type is a function's: it can be read, but a value
# holding one isn't built for the prover, which would take two functions that
# agree wherever they can be called to be different values.

fn pick b -> t : b~Bool, t~Type
    if b then (Nat -> Int) else Nat

enum Holder b : b~Bool
    Hold f : f~pick b

fn ident x -> r : x~Nat, r~Int
    x

fn clamp x -> r : x~Nat, r~Int
    if x > 0 then x else 0

lemma read h : h~Holder True
    ensures match h
        Hold f -> f 1 == f (0 + 1)

lemma read_false h : h~Holder True
    ensures match h
        Hold f -> f 1 == 0

lemma differ_false n h : n~Nat, h~Holder True, h == Hold ident
    ensures h != Hold clamp
