module shown_at_implied_types

# Two types whose refinements imply each other are equal, however each is
# written, and a value is shown alike at both.

import std.string (debug)
import std.collection.array (Bytes)

type Loose = n~Int, n > 0 - 1, 2 * n <= 511
type Always = n~Int, n >= 0 or n < 0
type Scalar = n~Int, 0 <= n, n < 0xD800 or 0xDFFF < n and n < 0x110000

record Box a
    v~a

fn at_bytes t x -> r : t~ghost Type, t == Bytes, x~t, r~String
    debug x

fn as_bytes t x -> r : t~ghost Type, t == Bytes, x~t, r~String
    debug (the Bytes x)

lemma bytes_agree t x : t~ghost Type, t == Bytes, x~t
    ensures at_bytes t x == as_bytes t x
    proof
        auto

lemma bytes_run
    ensures [at_bytes Bytes b"a", at_bytes (Array Loose) b"a"] == ["[97]", "[97]"]

fn at_ints t x -> r : t~ghost Type, t == Array Int, x~t, r~String
    debug x

lemma ints_run
    ensures at_ints (Array Always) b"a" == at_ints (Array Int) b"a"

fn at_char t x -> r : t~ghost Type, t == Char, x~t, r~String
    debug x

lemma char_run
    ensures at_char Scalar c'a' == at_char Char c'a'

# Inside other types.
fn at_box t x -> r : t~ghost Type, t == Box (List Bytes, Int), x~t, r~String
    debug x

lemma box_run
    ensures at_box (Box (List (Array Loose), Always)) (Box ([b"a", b""], 1)) == "Box ([[97], []], 1)"
