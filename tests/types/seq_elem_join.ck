module seq_elem_join

import std.collection.array
import std.collection.list

# A class's type is the instance's once the instance is known: a
# sequence's element type, `Seq.Elem (List ?)`, is the list's. A call on a
# literal whose type is made of such a type decides a type parameter with
# the other arguments, by their join, as the literal itself would.

fn to_list xs -> r : Seq s, xs~s, r~List (Seq.Elem s)
    match xs
        []        -> []
        x :: rest -> x :: to_list rest

lemma contains_to_list
    ensures contains (to_list [1, 2, 3]) 2
lemma contains_to_list_2
    ensures contains (to_list [1, 2, 3]) 5 == False
lemma contains_array_from
    ensures contains (array.from (to_list [1, 2, 3])) 2
lemma contains_to_list_3
    ensures contains (to_list "ab") 'b'

# A class of its own, with a type of its own.
class Box b
    type Item
    fn items x -> r : x~b, r~List Item

enum One a : a~Type
    One x : x~a

instance Box (One a)
    type Item = a
    fn items x
        match x
            One y -> [y]

lemma contains_items_one
    ensures contains (items (One 1)) 1
lemma contains_items_one_2
    ensures contains (items (One 1)) 2 == False

# Checked against a type: the literal's element type is the one expected.
record Holder
    xs~List Nat

fn empty -> h : h~Holder
    Holder (to_list [])

fn expected -> r : r~List Nat
    to_list [1]

# Through a `let`.
fn by_let -> r : r~Bool
    let shared = to_list [1, 2, 3]
    contains shared 9

lemma by_let_holds
    ensures by_let == False
