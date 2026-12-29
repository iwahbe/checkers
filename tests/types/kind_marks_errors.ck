module kind_marks_errors

record Holds f : f~(+Type -> Type)
    at~f Int

record Taken f : f~(-Type -> Type)
    at~f Int

# To the left of an `->`.
record Takes a
    run~(a -> Nat)

fn field x : x~Holds Takes
    0

# Not strictly positive: to the left of two.
record Twice a
    run~((a -> Nat) -> Nat)

fn twice x : x~Holds Twice
    0

# Held, not taken.
fn held x : x~Taken List
    0

# A value says which type it is.
enum Which a
    AtInt : a == Int

fn fixed x : x~Holds Which
    0

# Partly applied, a function, an alias.
record Both a b
    run~(b -> a)

fn partly x : x~Holds (Both Int)
    0

fn lambda x : x~Holds (\y -> Both y y)
    0

type Fn a = f~(a -> Nat)

fn alias x : x~Holds (\y -> Fn y)
    0

# Through another type, and an abstract one without a mark.
record Wraps a
    inside~List (Takes a)

fn through x : x~Holds Wraps
    0

export abstract record Sealed a
    item~a

fn abstract_type x : x~Holds Sealed
    0

# A parameter whose kind says nothing.
fn unmarked f x : f~ghost (Type -> Type), x~Holds f
    0

record Compose f g a : f~(Type -> Type), g~(+Type -> Type), a~Type
    of~f (g a)

fn composed x : x~Holds (Compose List Option)
    0

# Given for an implicit parameter.
fn need x -> r : x~Holds f, r~f Int
    x.at

fn holds_all xs -> n : Functor f, xs~f Int, n~Nat
    0

fn implicit x : x~Takes Int
    holds_all x

# One that asks a mark of its own argument.
record AnyShape g : g~((Type -> Type) -> Type)
    at~g Takes

fn asks_mark x : x~AnyShape Holds
    0

# No kind.
fn function x : x~(+Int -> Int)
    0

# Where a type is recursive, `+` is needed.
enum Rose f a : f~(Type -> Type), a~Type
    Rose x kids : x~a, kids~f (Rose f a)

enum Neg f : f~(-Type -> Type)
    Neg run : run~f (Neg f)

instance Functor Takes
    fn fmap g xs
        Takes (\n -> 0)

# Inferred, from a value.
fn inferred -> n : n~Nat
    let h = Holds (Takes (\n -> 0))
    0

# At a parameter, neither way without a mark, and only one way with it.
fn narrow f x -> r : f~ghost (+Type -> Type), x~f Int, r~f Nat
    x

# `f` may hold no smallest value: nothing says that a `Fix f` has none, nor
# that recursion on one ends.
enum Fix f : f~(+Type -> Type)
    In out : out~f (Fix f)

lemma no_values f x : f~ghost (+Type -> Type), x~Fix f
    ensures False

fn count x -> n : Functor f, x~Fix f, n~Nat
    match x
        In out ->
            let counts = fmap (\y -> count y) out
            0
