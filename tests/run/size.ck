module size

# Sizes computed when the program runs, by the type of what is measured:
# the same order the prover knows, and never shown as a number.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list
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

lemma size_shorter_list_less
    ensures size [5] < size [0, 0]
lemma size_string_by_chars
    ensures size "€x" == size "ab"
lemma size_bytes_by_length
    ensures size "€".bytes == size b"abc"
lemma size_ignores_sign
    ensures size (-4) == size 4
lemma size_tree_by_nodes
    ensures size (Node Leaf 100 Leaf) < size (Node Leaf 0 (Node Leaf 0 Leaf))
lemma size_record_adds_fields
    ensures size (Wrap [1, 2] 3) == size (Wrap [1, 2, 3, 4, 5] 0)
lemma size_field_ignores_sign
    ensures size (Meters (-7)) == size (Meters 7)
lemma size_tuple_adds_parts
    ensures size (1, Pair 2 3) == size (6, Pair 0 0)
lemma size_option_by_content
    ensures size (Some [1, 2]) > size (Some [3])
lemma size_bools_equal
    ensures size True == size False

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
        terminal.print_line (debug [larger "é" "ab", larger [[1, 2]] [[], []], larger (Node Leaf 1 Leaf) Leaf]) term
        terminal.print_line (debug (larger long (0 :: long), larger (Wrap long 0) (Wrap [] 999999))) term
        terminal.print_line (debug (size args)) term
        pure Success
