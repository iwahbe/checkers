module computed_field_match

# A `match` on a value with a field whose type is computed from its type's
# parameters: every constructor's arm is known, and the field is read at the
# type it has there.

enum Box b : b~Bool
    Full x : x~(if b then Nat else Unit)
    Empty

enum Twice f a : f~(Type -> Type)
    Both x : x~f (f a)

record Tagged b : b~Bool
    x~(if b then Nat else Unit)
    n~Nat

fn value t -> r : t~Box True, r~Nat
    match t
        Full x -> x
        Empty  -> 0

fn is_full b t -> r : b~Bool, t~Box b, r~Bool
    match t
        Full _ -> True
        Empty  -> False

# Its field's type is known from the parameter.
lemma by_value t : t~Box True
    ensures match t
        Full x -> x >= 0
        Empty  -> True

lemma by_value_false t : t~Box True
    ensures match t
        Full x -> x > 0
        Empty  -> True

lemma by_constructor t : t~Twice List Nat
    ensures match t
        Both x -> x == [] or len x > 0

lemma by_constructor_false t : t~Twice List Nat
    ensures match t
        Both x -> x != []

# The parameter isn't known: the constructor is, the field isn't.
lemma unknown b t : b~Bool, t~Box b
    ensures match t
        Full _ -> is_full b t
        Empty  -> not (is_full b t)

lemma unknown_false b t : b~Bool, t~Box b
    ensures is_full b t

lemma unknown_field b t : b~Bool, t~Box b
    ensures match t
        Full x -> x == x
        Empty  -> True

# In a condition, a function's body, a `have` and a postcondition.
lemma in_condition t : t~Box True, is_full True t
    ensures t == Full (value t)

lemma in_condition_false t : t~Box True, value t > 0
    ensures value t > 1

fn in_body t -> r : t~Box True, r~Box True, value r >= value t
    match t
        Full x -> Full (x + 1)
        Empty  -> Empty

fn in_body_false t -> r : t~Box True, r~Box True, value r > value t
    match t
        Full x -> Full (x + 1)
        Empty  -> Empty

lemma by_have t : t~Box True, is_full True t
    ensures value (in_body t) == value t + 1
    proof
        have value t >= 0

fn have_false t -> r : t~Box True, r~Nat
    have value t > 0
    value t

# Nested, and inside another type.
lemma nested o : o~Option (Box True)
    ensures match o
        Some (Full x) -> x >= 0
        _             -> True

lemma nested_false o : o~Option (Box True)
    ensures match o
        Some (Full x) -> x > 0
        _             -> True

lemma every xs : xs~List (Box True)
    ensures forall t : t~Box True, value t >= 0

lemma every_false xs : xs~List (Box True)
    ensures forall t : t~Box True, value t > 0

# What is written is what is read, and different values are different.
lemma written a : a~Nat
    ensures value (Full a) == a

lemma written_false a b : a~Nat, b~Nat
    ensures value (Full a) == value (Full b)

# A record's fields.
lemma field r : r~Tagged True
    ensures r.x >= 0 and r == Tagged r.x r.n

lemma field_false r : r~Tagged True
    ensures r.x == r.n
