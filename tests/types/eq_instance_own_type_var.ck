module eq_instance_own_type_var

# A class's function's own type variable (`u`, neither the class's type nor
# an instance's) can be any type, a function type included: an instance's
# function can't compare values of it, nor can a default, unless the
# class's signature of the function says `Eq u`. Each error is where the
# function compares them.

fn alike x y -> r : Eq a, x~a, y~a, r~Bool
    x == y

class Same t
    fn same x y z -> r : x~u, y~u, z~t, r~Bool
    fn in_list xs z -> r : xs~List u, z~t, r~Bool
    fn by_call x y z -> r : x~u, y~u, z~t, r~Bool
    fn by_default x y z -> r : x~u, y~u, z~t, r~Bool
        x != y

instance Same Int
    fn same x y z
        x == y
    fn in_list xs z
        xs == xs
    fn by_call x y z
        alike x y

# Allowed: the instance's own type variables, with `Eq` in its context.
instance Same (List e) : Eq e
    fn same x y z
        z == z
    fn in_list xs z
        z == z
    fn by_call x y z
        alike z z
