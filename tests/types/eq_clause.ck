module eq_clause

import std.collection.list

# `==` on a type the code doesn't know needs the clause `Eq` on that type.

fn without x y -> r : x~a, y~a, r~Bool
    x == y

fn with x y -> r : Eq a, x~a, y~a, r~Bool
    x == y

# Inside a type: `List a` compares where `a` does.
fn inside xs -> r : Eq a, xs~List a, r~Bool
    xs == []

fn inside_without xs -> r : xs~List a, r~Bool
    xs == []

# `Ord a` gives `Eq a`.
fn ordered x y -> r : Ord a, x~a, y~a, r~Bool
    x == y or x < y

# A type constructor parameter applied, and a class's type at one.
fn applied x y -> r : x~f Int, y~f Int, r~Bool
    x == y

fn applied_with x y -> r : Eq (f Int), x~f Int, y~f Int, r~Bool
    x == y

class Holder c
    type Item
    fn item x -> r : x~c, r~Item

fn items x y -> r : Holder a, x~a, y~a, r~Bool
    Holder.item x == Holder.item y

fn items_with x y -> r : Holder a, Eq (Holder.Item a), x~a, y~a, r~Bool
    Holder.item x == Holder.item y

# A clause the class declares on its type.
class Keyed c
    type Key : Eq Key
    fn key x -> k : x~c, k~Key

fn same_key x y -> r : Keyed a, x~a, y~a, r~Bool
    Keyed.key x == Keyed.key y

# Ghost code compares any values: there `Eq` holds of every type.
fn same f -> r : f~(Int -> Int), r~Int, f == f
    f 0

fn listed fs f -> r : fs~List (Int -> Int), f~(Int -> Int), contains fs f, r~Int
    f 0

# A call needs `Eq` at its types.
fn calls f -> r : f~(Int -> Int), r~Bool
    contains [f] f

record Endo a : a~Type
    run~a -> a

fn calls_endo e -> r : e~Endo Int, r~Bool
    with e e
