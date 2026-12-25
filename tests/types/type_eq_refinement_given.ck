module type_eq_refinement_given

# Where a type equation is given, a value of either side has the other's
# refinement, and a value checked against either must have it.

enum W t : t~Type
    IsNat x : x~Int, t == Nat
    Holds x : x~t

fn param t x -> r : t~ghost Type, t == Nat, x~Int, r~t
    x                                           # error E0450

fn both s t x -> r : s~ghost Type, t~ghost Type, s == Int, t == Nat, x~s, r~t
    x                                           # error E0450

fn in_tuple t p -> r : t~ghost Type, t == Nat, p~(Int, Int), r~(t, t)
    p                                           # error E0262

fn in_constructor t x -> r : t~ghost Type, t == Nat, x~Int, r~Option t
    Some x                                      # error E0450

fn in_lambda t -> r : t~ghost Type, t == Nat, r~(Int -> t)
    \x -> x                                     # error E0450

fn in_arm e x -> r : e~W t, x~Int, r~W t
    match e
        IsNat _ -> Holds x                      # error E0450
        Holds y -> Holds y

fn class_type x -> r : x~Int, r~Seq.Elem (List Nat)
    x                                           # error E0450

fn class_type_given s x -> r : s~ghost Type, Seq s, Seq.Elem s == U8, x~Int, 0 <= x, r~Seq.Elem s
    x                                           # error E0450

fn kept t x -> r : t~ghost Type, t == Nat, x~t, r~Nat
    x

fn list_kept t xs -> r : t~ghost Type, t == Nat, xs~List t, r~List Nat
    xs

fn list_plain t xs -> r : t~ghost Type, t == Nat, xs~List Int, r~List t
    xs                                          # error E0262

# Both refinements hold of a value of either.
fn two t lo x -> r : t~ghost Type, lo~Int, t == Nat, t == (n~Int, n > lo), x~Nat, r~(n~Int, n > lo)
    x

# Only in the arm the equation is given in.
fn out e x -> r : e~W t, x~t, r~Int, r >= 0
    let y = match e
        IsNat _ -> x + 1
        Holds _ -> 1
    y
