module the_lambda_differs

# Writing a lambda's type changes nothing about which function it is: two
# that differ, by what they do or by the type they do it at, stay two.

import std.collection.list
import std.string (debug)

lemma other_body vs rs : vs~List Int, rs~List Int, rs == list.map (\v -> v + 1) vs
    ensures rs == list.map (the (Int -> Int) (\v -> v + 2)) vs
    proof
        auto

# `debug` shows a `String` and a `Bytes` differently.
lemma by_type s : s~String
    ensures (the (String -> String) (\x -> debug x)) s == (the (Bytes -> String) (\x -> debug x)) (string.bytes s)
    proof
        auto

class Named a
    fn name x -> r : x~a, r~Int

instance Named Int
    transparent fn name x
        1

instance Named Bool
    transparent fn name x
        2

lemma by_class n b : n~Int, b~Bool
    ensures (the (Int -> Int) (\x -> name x)) n == (the (Bool -> Int) (\x -> name x)) b
    proof
        auto

