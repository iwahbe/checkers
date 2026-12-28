module closed_lemma_unproved_type_fn

# Showing a value whose type a function gives computes that type, and calls
# its `Debug` instance: a lemma that does isn't run where either isn't
# proved. The types and instances of other values don't count.

import std.string (Debug, debug)

fn divides n -> t : n~Int, t~Type
    if 1 / n == 1 then List Int else Int

record Box
    value~Int

instance Debug Box
    fn debug x
        if 1 / x.value == 1 then "one" else "other"

fn gives b -> t : b~Bool, t~Type
    if b then Box else Int

record Divides
    n~Int
    value~divides n

record Gives
    b~Bool
    value~gives b

record Holds a
    value~a

fn list x -> r : x~List Int, r~divides 1
    x

fn box x -> r : x~Box, r~gives True
    x

lemma field_function
    ensures debug (Divides 1 [2]) == ""

lemma nested_function
    ensures debug (Holds (Divides 1 [2])) == ""

lemma argument_function
    ensures debug (list [2]) == ""

lemma field_instance
    ensures debug (Gives True (Box 1)) == ""

lemma nested_instance
    ensures debug [Gives True (Box 1)] == ""

lemma argument_instance
    ensures debug (box (Box 1)) == ""

lemma neither
    ensures debug (Holds 1) == ""
