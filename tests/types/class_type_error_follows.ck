# An instance's type with an error is an error's type wherever it is computed,
# at any depth: no instance missing for it, nor `==` on it, is reported.
# `for_bool` and `beside` are missing one of their own.
module class_type_error_follows

import class_type_error_once.holder (Holder)

class Size a
    fn size x -> n : x~a, n~Int

instance Holder (List a)
    type Held = Missing
    fn held x
        x

fn direct xs -> n : xs~List Int, n~Int
    size (Holder.held xs)

fn nested xs -> n : xs~List Int, n~Int
    size (Some (Holder.held xs))

fn in_context xs -> r : xs~List Int, r~Bool
    [Holder.held xs] < [Holder.held xs]

fn written h -> n : h~Option (Holder.Held (List Int)), n~Int
    size h

fn compared xs -> r : xs~List Int, r~Bool
    Holder.held xs == Holder.held xs

fn for_bool b -> n : b~Bool, n~Int
    size b

fn beside xs b -> n : xs~List Int, b~Bool, n~Int
    size (Holder.held xs) + size b
