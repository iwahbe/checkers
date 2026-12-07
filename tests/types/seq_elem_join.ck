module seq_elem_join

import std.array
import std.list

# A class's type is the instance's once the instance is known: a
# sequence's element type, `Seq.Elem (List ?)`, is the list's. A call on a
# literal whose type is made of such a type decides a type parameter with
# the other arguments, by their join, as the literal itself would.

fn to_list xs -> r : Seq s, xs~s, r~List (Seq.Elem s)
    match xs
        []        -> []
        x :: rest -> x :: to_list rest

check list.contains (to_list [1, 2, 3]) 2
check list.contains (to_list [1, 2, 3]) 5 == False
check array.contains (array.from_list (to_list [1, 2, 3])) 2
check list.contains (to_list "ab") 'b'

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

check list.contains (items (One 1)) 1
check list.contains (items (One 1)) 2 == False
