module closed_lemma_unproved_debug

# A lemma that may show a value of a type whose `Debug` instance has an
# obligation not proved isn't run, however the value is shown; one that
# shows only others is, also where it mentions the type.

import std.string (Debug, debug, format)

record Box
    value~Int

instance Debug Box
    fn debug x
        if 1 / x.value == 1 then "one" else "other"

record Holder
    box~Box

fn pick b -> t : b~Bool, t~Type
    if b then Box else Int

record Late
    b~Bool
    value~pick b

class Has s
    type Part
    fn part x -> p : x~s, p~Part

instance Has Int
    type Part = Box
    fn part x
        Box x

fn shown x -> s : x~a, s~String
    debug x

fn shown_part x -> t : Has s, x~s, t~String
    debug (part x)

lemma direct
    ensures debug (Box 0) == ""

lemma nested
    ensures debug [Some (Box 0)] == ""

lemma in_field
    ensures debug (Holder (Box 0)) == ""

lemma in_computed_field
    ensures debug (Late True (Box 0)) == ""

lemma by_parameter
    ensures shown (Box 0) == ""

lemma by_class_type
    ensures shown_part 0 == ""

lemma by_template
    ensures format"{debug [Box 0]}" == ""

lemma shows_int
    ensures debug 1 == ""

lemma shows_field
    ensures shown (Box 1).value == ""

lemma compares
    ensures Box 0 == Box 1
