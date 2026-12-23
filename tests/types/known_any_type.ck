module known_any_type

# A call is a known value where its value is the same whatever a type
# parameter, or a `ghost` parameter, is.

import std.collection.array
import std.string (debug)

fn measure s -> r : s~String, r~Nat
    len s

fn list_of t -> r : t~ghost Type, r~List t
    []

lemma list_shown t n : t~ghost Type, n~Int
    ensures measure (debug (list_of t)) == 2
    proof
        auto

fn length_of t -> r : t~ghost Type, r~Nat
    count (array.repeat 3 7) 7

lemma never_shown t n : t~ghost Type, n~Int
    ensures length_of t == 3
    proof
        auto

fn above n x -> r : n~ghost Int, x~Int, r~Nat
    count (array.repeat 3 x) x

lemma ghost_value n : n~Int
    ensures above n 7 == 3
    proof
        auto

# Whether a precondition holds may depend on the `ghost` value.
fn within n x -> r : n~ghost Int, x~Int, x <= n, r~Nat
    if x == 7 then 1 else 2

lemma ghost_condition n : n~Int, n >= 7
    ensures within n 7 == 1
    proof
        auto

# Nor does a constructor hold its type's arguments: `[]`'s here.
lemma empty_length t n : t~ghost Type, n~Int
    ensures len (the (Array t) (array.concat [])) == 0
    proof
        auto
