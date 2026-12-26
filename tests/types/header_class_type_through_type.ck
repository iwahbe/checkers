# A class's functions name the types of the class of a clause on one of its
# own types, and of the classes that one holds.
module header_class_type_through_type

class Has s
    type Elem

class Mid s : Has s
    fn mid x -> r : x~s, r~s

class Outer s
    type Part : Mid Part
    fn part x y -> r : x~s, y~Has.Elem Part, r~Part

class Nested s
    type Item
    type Inner : Nested Inner, Nested.Item Inner == Item
    fn inners x -> r : x~s, r~List (Nested.Item Inner)

instance Has (List a)
    type Elem = a

instance Mid (List a)
    fn mid x
        x

instance Outer Int
    type Part = List String
    fn part x y
        [y]

fn generic x y -> r : Outer s, x~s, y~Has.Elem (Outer.Part s), r~Outer.Part s
    mid (part x y)

fn known -> r : r~List String
    generic 3 "a"
