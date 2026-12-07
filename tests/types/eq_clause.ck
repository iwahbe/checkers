module eq_clause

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

# Ghost code compares any values.
fn same f -> r : f~(Int -> Int), r~Int, f == f
    f 0
