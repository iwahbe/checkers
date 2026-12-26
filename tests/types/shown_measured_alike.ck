module shown_measured_alike

# A refinement changes neither how a number is shown nor what a value
# measures: to the prover and when run, `debug` and `size` give at a type
# what they give at the type it refines.

import std.string (debug)
import std.collection.array

type Small = n~Int, 0 <= n, n < 256

fn by_int n -> r : n~Int, r~String
    debug n

fn by_ints ns -> r : ns~List Int, r~String
    debug ns

fn by_array ns -> r : ns~Array Int, r~String
    debug ns

fn byte_list -> r : r~List U8
    [97]

fn smaller xs ys -> r : xs~Array Small, ys~Array Small, r~Bool
    size xs < size ys

lemma char c : c~Char
    ensures debug c == by_int c

lemma list ns : ns~List U8
    ensures debug ns == by_ints ns

lemma packed ns : ns~Array U32
    ensures debug ns == by_array ns

lemma measured xs ys : xs~Bytes, ys~Bytes
    ensures smaller xs ys == (size xs < size ys)

lemma char_run
    ensures debug c'a' == by_int c'a'

lemma list_run
    ensures debug byte_list == by_ints [97]

lemma measured_run
    ensures smaller b"a" b"b" == (size b"a" < size b"b")
