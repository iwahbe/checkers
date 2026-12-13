module positivity_span

# E0354 points at what puts the type where it isn't strictly positive.

# Left of an `->` in a function's result.
enum Later
    MkLater f : f~(Nat -> (Later -> Nat))

record Neg a
    run~(a -> Nat)

# The argument of a type that uses it negatively.
record Held
    x~Nat
    h~(Nat, Neg (List Held))

# Through an equation, the field's type.
enum Eq
    MkEq t f : t~Type, f~(t -> Nat), t == Eq
