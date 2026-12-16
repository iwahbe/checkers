module literal_own_types

# A module of a program that declares its own `String`, `List` and `Char`:
# its literals are still the standard library's strings, lists and
# characters, never these and never an error.

export enum String
    Text

export enum List
    Empty

export enum Char
    Letter

lemma string_literals_equal
    ensures "ab" == "ab"
lemma list_literals_equal
    ensures [1, 2] == [1, 2]
lemma char_literals_equal
    ensures c'a' == c'a'
lemma bytes_literals_equal
    ensures b"ab" == b"ab"
