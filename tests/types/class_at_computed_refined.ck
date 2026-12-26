module class_at_computed_refined

# A class used at a type that computes to a refinement has the base type's
# functions, as one used at the refinement itself: what they give is checked.

import std.seq (Seq)

type Small = n~Int, n < 3

fn pick b -> t : b~Bool, t~Type
    if b then Int else Small

class Make a
    fn make x -> r : x~a, r~a

instance Make Int
    fn make x
        x + 10

fn itself x -> r : x~Small, r~Small
    Make.make x                                 # error E0456

fn by_function x -> r : x~pick False, r~pick False
    Make.make x                                 # error E0456

fn by_class x -> r : x~Seq.Elem (List Small), r~Seq.Elem (List Small)
    Make.make x                                 # error E0456

fn generic x xs -> r : Seq s, Make (Seq.Elem s), x~Seq.Elem s, xs~s, r~Seq.Elem s
    Make.make x

fn passed x xs -> r : x~Small, xs~List Small, r~Small
    generic x xs                                # error E0456

fn unrefined x xs -> r : x~Int, xs~List Int, r~Int
    generic x xs
