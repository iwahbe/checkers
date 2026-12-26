# A string is its characters to the prover.
module string_characters

import std.char
import std.string

lemma one_character s t : s~String, t~String, s ++ t == "é"
    ensures s == "" or t == ""

lemma one_byte s c : s~String, c~Char, s == string.from_char c, len s.bytes == 1
    ensures char.code c < 128

lemma same_bytes s t : s~String, t~String, s.bytes == t.bytes
    ensures s == t
