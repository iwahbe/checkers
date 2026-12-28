module debug_by_type

# `debug` shows a value as its type says: at two types of one sort (a
# `String` and its bytes), it is two functions.

import std.string
import std.string (debug)

lemma direct s : s~String
    ensures debug s == debug (string.bytes s)
    proof
        auto

fn shown x -> s : x~a, s~String
    debug x

fn through s -> r : s~String, r~Bool, r
    shown (Some s) == shown (Some (string.bytes s))

# At one type, one function.
lemma same_type s : s~String
    ensures shown (Some s) == debug (Some s)
    proof
        auto

lemma at_variable x : x~a
    ensures shown x == debug x
    proof
        auto
