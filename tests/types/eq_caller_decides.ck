module eq_caller_decides

# `==` on a type the caller decides, other than a type parameter: a type
# constructor parameter applied, and a class's type at a type parameter.
# Each needs `Eq`, so each use must give a type that compares.

record Endo a : a~Type
    run~a -> a

record Box a : a~Type
    item~a

fn applied x y -> r : Eq (f Int), x~f Int, y~f Int, r~Bool
    x == y

fn endo n -> e : n~Int, e~Endo Int
    Endo (\m -> m + n)

fn applied_endo n -> r : n~Int, r~Bool
    applied (endo n) (endo n)

fn applied_box n -> r : n~Int, r~Bool
    applied (Box n) (Box n)

class Holder c
    type Item
    fn item x -> r : x~c, r~Item

record Fn
    f~Int -> Int

instance Holder Fn
    type Item = Int -> Int
    fn item x
        x.f

instance Holder Int
    type Item = String
    fn item x
        "number"

fn items x y -> r : Holder a, Eq (Holder.Item a), x~a, y~a, r~Bool
    Holder.item x == Holder.item y

fn items_fn x -> r : x~Fn, r~Bool
    items x x

fn items_int x -> r : x~Int, r~Bool
    items x x
