module mult_no_effect

# `ghost` and `own` written where they do nothing: E0410 at the keyword.

# A type's parameters exist only in types.
export record Tagged src : src~ghost Bytes
    n~Nat

export enum Wrap a : a~own Type
    Wrap x : x~a

# A call's result is its value.
export fn twice x -> r : x~Int, r~ghost Int
    x + x

# `own` on a result makes a function to call exactly once; `a` is none.
export fn same x -> r : x~own a, r~own a
    x

# An alias's binder names its values.
export type Pos = x~ghost Int, x > 0

export type Once = k~own (Unit -> Unit)

# A lemma's parameters exist only for proofs.
lemma plus_zero x : x~ghost Int
    ensures x + 0 == x

lemma any x : x~own a
    ensures True

# A class's type's binder names its values.
export class Small t
    type Item : u~ghost Int, u < 256
    fn item x -> r : x~t, r~Item

# Where they do something: no warning.
export record Proved
    n~Nat
    p~ghost Nat

export fn call k -> r : k~own (Unit -> Int), r~own (Unit -> Int)
    k

export fn erased n x -> r : n~ghost Nat, x~Int, r~Int
    x

lemma by_type t x : t~ghost Type, x~t
    ensures x == x

lemma once f : f~own (Unit -> Unit)
    ensures True
