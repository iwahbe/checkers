# An instance's signature has a type variable of its own wherever the
# class's has one (E0365 at the type that differs): `pair`'s `y` reuses
# `b` for the class's `c`, `first`'s `x` has `Int` for the class's `b`, and
# `same`'s result `Int` for the class's `b`, which is `b` there too. One
# with more type variables than the class's is E0365 as well (`wide`).
module instance_type_variables

class C a
    fn pair w x y -> r : w~a, x~b, y~c, r~c
    fn first w x -> r : w~a, x~b, r~b
    fn same w x -> r : w~a, x~b, r~b
    fn wide w x -> r : w~a, x~List b, r~List b

instance C Int
    fn pair w x y -> r : w~Int, x~b, y~b, r~b
        x
    fn first w x -> r : w~Int, x~Int, r~Int
        x
    fn same w x -> r : w~Int, x~b, r~Int
        0
    fn wide w x -> r : w~Int, x~List b, r~List c
        []
