module computed_field_shown

# A counterexample shows a field whose type is computed from its type's
# parameters with its value, one of the type it has there.

import std.collection.bag (Bag)

fn pick n -> t : n~Nat, t~Type
    match n
        0 -> Nat
        1 -> String
        2 -> (Nat -> Int)
        3 -> List Nat
        4 -> (x~Int, x < 0)
        5 -> Bag Nat
        _ -> Unit

enum Box b : b~Bool
    Full x : x~(if b then Nat else Unit)
    Empty

enum Case n : n~Nat
    Of x : x~pick n

record Tagged b : b~Bool
    x~(if b then Nat else String)
    n~Nat

# A field's type computed from an earlier field.
record Any
    n~Nat
    v~pick n

# A value inside another of its type.
enum Nest b : b~Bool
    Next x : x~(if b then Nest b else Unit)
    Last n : n~Nat

enum Never

# No value is a `Sure` where `b` is false.
enum Perhaps b : b~Bool
    Sure x : x~(if b then Nat else Never)
    Unsure

# No value until `n` is 6.
enum Late n : n~Nat
    Later x : x~(if n < 6 then Never else Nat)

# Every value holds another, without end.
enum Endless n : n~Nat
    More x : x~(if n < 1000000 then Endless (n + 1) else Unit)

enum Twice f a : f~(Type -> Type), a~Type
    Both x : x~f (f a)
    Neither

fn is_full b t -> r : b~Bool, t~Box b, r~Bool
    match t
        Full _ -> True
        Empty  -> False

fn value t -> r : t~Box True, r~Nat
    match t
        Full x -> x
        Empty  -> 1

lemma number t : t~Box True
    ensures value t > 0

lemma nested o : o~(Bool, Option (Box True))
    ensures match o
        (_, Some t) -> value t > 2
        _           -> True

lemma in_list ts : ts~List (Box True)
    ensures match ts
        _ :: _ :: t :: _ -> value t > 0
        _                -> True

lemma record_field r : r~Tagged True
    ensures r.x > r.n

lemma text t : t~Case 1
    ensures match t
        Of s -> len s < 3

lemma text_in_record r : r~Tagged False, len r.x == r.n
    ensures r.n < 2

lemma function t : t~Case 2
    ensures match t
        Of f -> f 1 == 0

lemma numbers t : t~Case 3
    ensures match t
        Of xs -> len xs < 2

lemma refined t : t~Case 4
    ensures match t
        Of x -> x < -5

lemma bag_field a b : a~Case 5, b~Case 5
    ensures a == b

# The parameter isn't known: its value in the counterexample says the type.
lemma unknown b t : b~Bool, t~Box b
    ensures not (is_full b t)

lemma unknown_true b t : b~Bool, t~Box b, b
    ensures not (is_full b t)

lemma unknown_case n t : n~Nat, t~Case n, n > 0
    ensures match t
        Of _ -> n > 4

lemma earlier_field a : a~Any
    ensures a.n < 1

lemma by_forall
    ensures forall t : t~Box True, value t > 0

lemma by_forall_type : 1 == 1
    ensures forall b t : b~Bool, t~Box b, not (is_full b t)

lemma recursive t : t~Nest True
    ensures match t
        Next (Last n) -> n > 0
        _             -> True

lemma recursive_deep t : t~Nest True
    ensures match t
        Next (Next (Next _)) -> False
        _                    -> True

lemma by_function f t : f~(Nat -> Bool), t~Box (f 1), f 1
    ensures not (is_full (f 1) t)

lemma by_bytes bs t : bs~Bytes, t~Box (len bs > 0)
    ensures not (is_full (len bs > 0) t)

lemma no_value b t : b~Bool, t~Perhaps b, not b
    ensures match t
        Sure _ -> False
        Unsure -> False

lemma late n t : n~Nat, t~Late n
    ensures match t
        Later _ -> False

lemma endless t : t~Endless 0
    ensures t != t

# What the type is computed from isn't given.
lemma not_named n _b t : n~Nat, _b~Bool, t~Box _b
    ensures match (n, t)
        (_, Full _) -> n > 0
        _           -> True

lemma not_given n t : n~Nat, t~Twice f a
    ensures match (n, t)
        (_, Both _) -> n > 0
        _           -> True

lemma sealed xs t : xs~Array Nat, t~Box (len xs == 0)
    ensures not (is_full (len xs == 0) t)
