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

lemma holds
    ensures "ab" == "ab"
lemma holds_holds
    ensures [1, 2] == [1, 2]
lemma holds_2
    ensures c'a' == c'a'
lemma holds_3
    ensures b"ab" == b"ab"
