module eq_computed_type

# `==` on a type computed from a value: whether it is a function can't be
# known, so comparing is a type error.

fn pick b -> t : b~Bool, t~Type
    if b then (Nat -> Nat) else Nat

fn by_param b x y -> r : b~Bool, x~pick b, y~pick b, r~Bool
    x == y

fn inside b x y -> r : b~Bool, x~List (pick b), y~List (pick b), r~Bool
    x == y

# A field whose type is computed from an earlier field.
record ByField
    b~Bool
    v~pick b

fn by_field x y -> r : x~ByField, y~ByField, r~Bool
    x == y

fn by_field_inside x y -> r : x~Option ByField, y~Option ByField, r~Bool
    x == y

# A field whose type is an earlier, `ghost`, field.
record AnyValue
    t~ghost Type
    v~t

fn by_ghost_field x y -> r : x~AnyValue, y~AnyValue, r~Bool
    x == y

# Through a type parameter: the type argument holds such a field.
fn same x y -> r : Eq a, x~a, y~a, r~Bool
    x == y

fn through x y -> r : x~ByField, y~ByField, r~Bool
    same x y

# Allowed: a field whose type is computed from an earlier field, where
# what that type holds is known whatever the field's value.
record Counted n : n~Nat
    items~List Int

record Sized
    n~Nat
    v~Counted n

fn sized x y -> r : x~Sized, y~Sized, r~Bool
    x == y

fn by_known x y -> r : x~pick False, y~pick False, r~Bool
    x == y
