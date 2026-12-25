module class_type_refined_late

# A class's type at an instance has the refinement of the type the instance
# gives, where the instance is found only after the value is checked too.

import std.seq (Seq)

type Small = n~Int, n < 3

record Class s : Seq s
    e~Seq.Elem s

fn field n -> r : n~Int, r~Class (List Small)
    Class n                                     # error E0450

fn field_ok n -> r : n~Int, n < 3, r~Class (List Small)
    Class n

fn read c -> r : c~Class (List Small), r~Int, r < 3
    c.e

lemma never
    ensures read (Class 5) == 5                 # error E0450

enum Maybe s : Seq s
    No
    Yes e : e~Seq.Elem s

fn constructor n -> r : n~Int, r~List (Maybe (List Small))
    [No, Yes n]                                 # error E0450

fn param x xs -> r : Seq s, x~Seq.Elem s, xs~s, r~Seq.Elem s
    x

fn call n xs -> r : n~Int, xs~List Small, r~Int
    param n xs                                  # error E0450

fn call_known n xs -> r : n~Int, xs~List Small, r~Int
    if n < 3 then param n xs else 0

fn nested n xs -> r : n~Int, xs~List (List Small), r~List Int
    param [0, n] xs                             # error E0450

fn result n -> r : n~Int, r~Seq.Elem (List Small)
    n                                           # error E0450

fn inside xs ys -> r : Seq s, xs~List (Seq.Elem s), ys~s, r~Int
    len xs

fn elements n ys -> r : n~Int, ys~List Small, r~Int
    inside [n] ys                               # error E0450

fn existing xs ys -> r : xs~List Int, ys~List Small, r~Int
    inside xs ys                                # error E0262

fn takes f xs -> r : Seq s, f~(Seq.Elem s -> Int), xs~s, r~Int
    0

fn gives f xs -> r : Seq s, f~(Int -> Seq.Elem s), xs~s, r~Int
    0

fn below x -> r : x~Int, x < 3, r~Int
    x

fn negative x -> r : x~Int, x < 0, r~Int
    x

fn argument xs -> r : xs~List Small, r~Int
    takes below xs + takes negative xs          # error E0450

fn returned f xs -> r : f~(Int -> Int), xs~List Small, r~Int
    gives f xs                                  # error E0262

lemma about x xs : Seq s, x~Seq.Elem s, xs~s
    ensures param x xs == x

fn have_it n xs -> r : n~Int, xs~List Small, r~Int
    have about n xs                             # error E0450
    n

class Hold s
    type In
    fn put x -> r : x~In, r~s

instance Hold (List a)
    type In = a
    fn put x
        [x]

fn class_function n -> r : n~Int, r~List (List Small)
    Hold.put (Hold.put n)                       # error E0450
