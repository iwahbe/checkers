module equation_invariant

# A parameter a constructor's type equation fixes is invariant: the value
# says which type it is.

export enum F t : t~Type
    FNat x : x~Int, t == Nat
    FInt x : x~Int, t == Int

export fn only_int e -> n : e~F Int, n~Int
    match e
        FInt x -> x

export fn by_arg e -> n : e~F Nat, n~Int
    only_int e                                  # error E0262: `FNat` makes an `F Nat`

export fn by_result e -> f : e~F Nat, f~F Int
    e                                           # error E0262

# Mentioned anywhere in the equation, not only as a whole side.
export enum G t : t~Type
    GList x : x~Int, t == List Int

export fn deep e -> f : e~G (List Nat), f~G (List Int)
    e                                           # error E0262

# An abstract type can't mark such a parameter.
export abstract enum H +t : t~Type              # error E0359
    HNat x : x~Int, t == Nat

export abstract enum K -t : t~Type              # error E0359
    KNat x : x~Int, t == Nat

# Nor can a recursive type nest through one: under `t == a`, `R` would be
# to the left of the `->` in `f`.
export enum P t : t~Type
    PFun a f : a~Type, f~(a -> Nat), t == a

export enum R
    Leaf
    Node p : p~P R                              # error E0354
