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

# Invariant isn't negative: a recursive type may still hold one at itself.
export enum M t : t~Type
    MNat x : x~Int, t == Nat
    MAny x : x~t

export enum R
    Leaf
    Node m : m~M R

# A type's own equation: equal types are identical, so a `Same Nat Nat`
# is no `Same Int Nat`, where `a == b` doesn't hold.
export record Same a b : a == b
    tag~Int

export fn cast p x -> r : p~Same a b, x~a, r~b
    x

export fn cast_all ps x -> r : ps~List (Same a b), x~a, r~b
    x

export fn pass ps -> qs : ps~List (Same a b), qs~List (Same a b)
    ps

export fn nat_same -> s : s~Same Nat Nat
    Same 0

export fn direct -> r : r~Nat
    cast nat_same (-5)                          # error E0294, E0262

export fn in_list -> r : r~Nat
    cast_all [nat_same] (-5)                    # error E0294, E0262

export fn through_identity -> r : r~Nat
    cast_all (pass [nat_same]) (-5)             # error E0294, E0262

export abstract record Both +a b : a == b       # error E0359
    tag~Int
