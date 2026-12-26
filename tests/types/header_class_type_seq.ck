# A class over `Seq` builds from its elements, and a class over that one
# from another sequence of the same elements.
module header_class_type_seq

import std.collection.array

class Build s : Seq s
    fn nil -> r : r~s
    fn cons x xs -> r : x~Seq.Elem s, xs~s, r~s
    lemma cons_first x xs : x~Seq.Elem s, xs~s
        ensures Seq.uncons (cons x xs) == Some (x, xs)

class From s : Build s
    fn from xs -> r : Seq t, xs~t, Seq.Elem t == Seq.Elem s, r~s
        match xs
            []        -> nil
            x :: rest -> cons x (from rest)

instance Build (List a)
    fn nil
        []
    fn cons x xs
        x :: xs

instance From (List a)

instance Build (Array a)
    fn nil
        array.from []
    fn cons x xs
        array.repeat 1 x ++ xs
    lemma cons_first x xs
        proof
            have array.repeat_at 1 x 0

instance From (Array a)

fn known xs -> r : xs~Array Int, r~List Int
    from xs
