# core.ck — the built-in types and the classes the compiler knows by name.
# `std.prelude` re-exports them, so every program has them without an import.
# The built-in sequence types are each in a module of their own: `List` in
# `std.collection.list`, `Array` and `Bytes` in `std.collection.array`,
# `String` in `std.string`; `Seq` is in `std.seq`.
module std.core

# The type of types: `a~Type` says that `a` is a type, so `List a` is a
# list of any type `a`. Built into the compiler.
export abstract enum Type

# Built-in types; their values come from literals and primitives.
export abstract enum Int

# `False` or `True`.
export enum Bool
    False
    True

# The type with one value: `()`, which is `Unit`, as a type and a value.
export record Unit

# A value of type `a`, or nothing.
export enum Option a : a~Type
    None
    Some x : x~a

# An error of type `e` (`Err`) or a value of type `a` (`Ok`): the error comes first.
export enum Result e a : e~Type, a~Type
    Ok x  : x~a
    Err x : x~e

# The natural numbers are a refinement of the integers.
export type Nat = n~Int, n >= 0

# Fixed-width numbers are refinements of Nat and Int.
export type U8 = n~Nat, n < 256

# An unsigned 16-bit number.
export type U16 = n~Nat, n < 65536
# An unsigned 32-bit number.
export type U32 = n~Nat, n < 4294967296
# An unsigned 64-bit number.
export type U64 = n~Nat, n < 18446744073709551616
# A signed 8-bit number.
export type I8 = n~Int, -128 <= n, n < 128
# A signed 32-bit number.
export type I32 = n~Int, -2147483648 <= n, n < 2147483648
# A signed 64-bit number.
export type I64 = n~Int, -9223372036854775808 <= n, n < 9223372036854775808

# A Unicode scalar value.
export type Char = n~Nat, n < 0x110000, (n < 0xD800 or 0xE000 <= n)

# Logical negation.
export transparent fn not b -> r : b~Bool, r~Bool
    if b then False else True

# Whether `o` holds a value. It compares `o` with `None` without `==`, so
# the type of what `o` holds needs no `Eq`.
#
# ```
# lemma is_some_of_some
#     ensures is_some (Some 1)
# lemma is_some_of_none
#     ensures not (is_some (the (Option Int) None))
# ```
export transparent fn is_some o -> r : o~Option a, r~Bool
    match o
        Some _ -> True
        None   -> False

# Whether `o` is `None`: `not (is_some o)`. The type of what `o` would hold
# needs no `Eq`.
#
# ```
# lemma is_none_of_none
#     ensures is_none (the (Option Int) None)
# lemma is_none_of_some
#     ensures not (is_none (Some 1))
# ```
export transparent fn is_none o -> r : o~Option a, r~Bool
    match o
        Some _ -> False
        None   -> True

# ── Equality ─────────────────────────────────────────────────────────────────

# Values that compare with `==` and `!=`. Generic code that compares values
# of a type it doesn't know needs this clause on that type. A type has it
# when its values compare: the built-in types that compare, and a tuple,
# record or enum whose fields' types all have it. Functions, actions,
# capabilities, cowns, futures, files and process handles don't. Outside its
# module, an abstract type has it only where its module declares
# `instance Eq T`. `==` compares values part by part: an instance writes
# nothing.
export class Eq a

# ── Order ────────────────────────────────────────────────────────────────────

# A total order: `le x y` says `x` comes before `y`, or with it. Sorting
# (`list.sort`, `array.sort`) uses one. Each instance proves the lemmas.
export class Ord a : Eq a
    # Whether `x` comes before `y` or with it.
    fn le x y -> r : x~a, y~a, r~Bool
    # Coming before is transitive.
    lemma trans x y z : x~a, y~a, z~a, le x y, le y z
        ensures le x z
    # Any two values are in order one way or the other.
    lemma total x y : x~a, y~a
        ensures le x y or le y x
    # Two values each before the other are equal.
    lemma antisym x y : x~a, y~a, le x y, le y x
        ensures x == y

# Every value comes with itself.
export lemma refl x : Ord a, x~a
    ensures le x x
    proof
        have total x x

# Numbers, by size; this is also the order of `Nat`, `Char` and the
# fixed-width numbers.
instance Ord Int
    transparent fn le x y
        x <= y

# `False` before `True`.
instance Ord Bool
    transparent fn le x y
        not x or y

# `None` before every `Some`, which are ordered by what they hold.
instance Ord (Option a) : Ord a
    transparent fn le p q
        match p
            None   -> True
            Some x ->
                match q
                    None   -> False
                    Some y -> Ord.le x y
    lemma trans p q r
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y ->
                            match r
                                None   -> auto
                                Some z -> have Ord.trans x y z
    lemma total p q
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y -> have Ord.total x y
    lemma antisym p q
        proof
            match p
                None   -> auto
                Some x ->
                    match q
                        None   -> auto
                        Some y -> have Ord.antisym x y

# ── Operators (M24) ──────────────────────────────────────────────────────────
# On numbers, `+ - *`, negation and comparisons are built in. On another
# type they are its instance's: `x + y` is `add x y`, `-x` is `neg x`, and
# `x <= y` is `le x y` (`x < y` is `not (le y x)`).

# Values with `+`.
export class Add a
    fn add x y -> r : x~a, y~a, r~a

# Values with `-`.
export class Sub a
    fn sub x y -> r : x~a, y~a, r~a

# Values with `*`.
export class Mul a
    fn mul x y -> r : x~a, y~a, r~a

# Values with negation, `-x`.
export class Neg a
    fn neg x -> r : x~a, r~a

# Values with an associative `+` and a `zero` it leaves alone.
export class Monoid a
    fn zero -> r : r~a
    # Adding three values doesn't depend on which two come first.
    lemma assoc x y z : Add a, x~a, y~a, z~a
        ensures (x + y) + z == x + (y + z)
    # `zero` on the left changes nothing.
    lemma zero_add x : Add a, x~a
        ensures zero + x == x
    # `zero` on the right changes nothing.
    lemma add_zero x : Add a, x~a
        ensures x + zero == x

instance Add Int
    transparent fn add x y
        x + y

instance Sub Int
    transparent fn sub x y
        x - y

instance Mul Int
    transparent fn mul x y
        x * y

instance Neg Int
    transparent fn neg x
        0 - x

instance Monoid Int
    transparent fn zero
        0

# ── Functors (M25) ───────────────────────────────────────────────────────────

# A container whose elements a function can be applied to, keeping its
# shape: `List`, `Option`, and `Array` (in `std.collection.array`).
export class Functor f : f~(+Type -> Type)
    # `g` applied to each element.
    fn fmap g xs -> ys : g~(a -> b), xs~f a, ys~f b
    # Applying the identity changes nothing.
    lemma fmap_id xs : xs~f a
        ensures fmap (\x -> x) xs == xs
    # Applying `h` then `g` is applying both at once.
    lemma fmap_comp g h xs : g~(b -> c), h~(a -> b), xs~f a
        ensures fmap (\x -> g (h x)) xs == fmap g (fmap h xs)

instance Functor Option
    transparent fn fmap g o
        match o
            None   -> None
            Some x -> Some (g x)

# `g` applied to the value; an error stays as it is.
instance Functor (Result e)
    transparent fn fmap g r
        match r
            Ok x  -> Ok (g x)
            Err e -> Err e

# ── Sizes ────────────────────────────────────────────────────────────────────

# How much a value of type `a` holds: what `size` gives. Sizes of values of
# the same type compare (`<`, `<=`, `==`), and that is all they do.
export abstract enum Size +a : a~Type

# Sizes in their order: what `list.sort` and `math.min` take them by.
instance Ord (Size a)
    transparent fn le x y
        x <= y

# How much `x` holds, however deep. Each element of a list or an array,
# each character of a string and each constructor that has fields is a
# part: the value with fewer parts is smaller, and of two with as many, the
# one whose numbers' distances from zero add up to less. So a part of `x`,
# or the rest `uncons` leaves, is smaller than `x`.
export fn size x -> r : x~a, r~Size a
    __builtin

# `x`, as a value of type `t`: `the (Option Int) None` is `None` at
# `Option Int`. It says the type of a value whose type nothing else tells.
export transparent fn the t x -> r : t~ghost Type, x~t, r~t, r == x
    x

# Two values, `first` and then `second`. A tuple is pairs: `(x, y)` is
# `Pair x y`, and `(x, y, z)` is `Pair x (Pair y z)`, as values, types and
# patterns.
export record Pair a b : a~Type, b~Type
    first~a
    second~b

# A proof, whose type `Proof P` says what it proves: this type, refined by
# `P`. Only the compiler names it, and only `auto`, `admit` and a lemma's
# call give one.
enum Proof
    Proved
