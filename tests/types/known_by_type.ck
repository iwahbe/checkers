module known_by_type

# A call that shows a value by a type parameter is no known value where
# the type decides how.

import std.collection.array
import std.string (debug)

fn measure s -> r : s~String, r~Nat
    len s

fn empty_of t -> r : t~ghost Type, r~Array t
    array.concat []

# Nothing fixes the type at a call.
fn unfixed u -> r : u~Unit, r~Array a
    array.concat []

# `debug` shows an empty `Array U8` as `b""`, any other as `[]`.
lemma at_every t n : t~ghost Type, n~Int
    ensures measure (debug (empty_of t)) == 2
    proof
        auto

lemma free n : n~Int
    ensures measure (debug (unfixed ())) == 2
    proof
        auto

lemma at_bytes
    ensures measure (debug (empty_of U8)) == 3

lemma absurd n : n~Int
    ensures False
    proof
        have at_every U8 n
        have at_bytes

# Every empty list is shown as `[]`.
fn none_of t -> r : t~ghost Type, r~List t
    []

lemma list_at_every t n : t~ghost Type, n~Int
    ensures measure (debug (none_of t)) == 2
    proof
        auto
