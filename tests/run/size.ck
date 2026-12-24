module size

# Sizes computed when the program runs, by the type of what is measured:
# the same order the prover knows, and never shown as a number.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list
import std.collection.array
import std.math

export enum Tree
    Leaf
    Node l v r : l~Tree, v~Int, r~Tree

export record Wrap
    items~List Int
    count~Nat

export record Meters
    m~Int

export record Pair
    a~Int
    b~Int

# Holds a list of itself: a value of its type is larger than any in it.
export enum Rose
    Rose value kids : value~Int, kids~List Rose

lemma size_by_elements
    ensures size [5] < size [0, 0]
lemma size_of_elements
    ensures size [[], []] < size [[1, 2, 3]]
lemma size_of_array_elements
    ensures size (array.from [[], []]) < size (array.from [[1, 2, 3]])
lemma size_string_by_chars
    ensures size "€x" == size "ab"
lemma size_of_strings
    ensures size ["", ""] < size ["abc"]
lemma size_ignores_sign
    ensures size (-4) == size 4
lemma size_ties_by_numbers
    ensures size [1, 2] < size [2, -2]
lemma size_ties_by_bytes
    ensures size b"ab" < size b"ac"
lemma size_parts_before_numbers
    ensures size (Node Leaf 100 Leaf) < size (Node Leaf 0 (Node Leaf 0 Leaf))
lemma size_record_of_fields
    ensures size (Wrap [1, 2] 9) < size (Wrap [0, 0, 0] 0)
lemma size_field_ignores_sign
    ensures size (Meters (-7)) == size (Meters 7)
lemma size_nested_records
    ensures size (1, Pair 2 3) == size (6, Pair 0 0)
lemma size_constructor_without_fields
    ensures size (Some (Some 0)) > size (Some None)
lemma size_nested_type
    ensures size [Rose 9 [], Rose 9 []] < size [Rose 0 [Rose 0 [], Rose 0 []]]
lemma size_bools_equal
    ensures size True == size False
lemma size_of_size
    ensures size (size [1, 2]) == size (size [2, 1])

# Sizes are ordered (`Ord`): sorted, and the least of two.
lemma sizes_sort
    ensures list.sort [size [1, 2], size [], size [3]] == [size [], size [3], size [1, 2]]
lemma sizes_min
    ensures math.min (size "abc") (size "x") == size "y"

# At a type parameter: given the type's descriptor.
fn larger x y -> r : x~a, y~a, r~Bool
    size x > size y

fn deep n acc -> r : n~Nat, acc~List Nat, r~List Nat
    if n == 0 then acc else deep (n - 1) (n :: acc)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let long = deep 1000000 []
        let nested = array.from [[1, 2], [3]]
        terminal.print_line (debug [larger "é" "ab", larger [[1, 2]] [[], []], larger (Node Leaf 1 Leaf) Leaf]) term
        terminal.print_line (debug (larger long (0 :: long), larger (Wrap long 0) (Wrap [] 999999))) term
        terminal.print_line (debug (larger nested (array.from [[1, 2], [2]]), larger nested (array.from [[1, 2], [3]]))) term
        terminal.print_line (debug (larger (size nested, 1) (size nested, 0), larger args [b""])) term
        terminal.print_line (debug (size args)) term
        pure Success
