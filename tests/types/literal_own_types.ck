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

check "ab" == "ab"
check [1, 2] == [1, 2]
check c'a' == c'a'
check b"ab" == b"ab"
