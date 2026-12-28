module type_eq_wanted

import std.collection.list

# Each use must meet the type equation: an unknown is solved by it, and a
# type that doesn't meet it is refused.

fn first_byte xs -> r : Seq s, Seq.Elem s == U8, xs~s, r~Option U8
    match xs
        []     -> None
        x :: _ -> Some x

lemma first_byte_of_bytes
    ensures first_byte b"\x07" == Some 7
lemma first_byte_of_list
    ensures first_byte (list.from b"\x07") == Some 7
lemma first_byte_empty_solved
    ensures first_byte [] == None

fn from_text s -> r : s~String, r~Option U8
    first_byte s

fn from_ints xs -> r : xs~List Int, r~Option U8
    first_byte xs
