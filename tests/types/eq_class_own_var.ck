module eq_class_own_var

# Where the clause `Eq` goes for a comparison in an instance's function or
# a class's default: the instance's context for the instance's own type
# variables (`e`), the class's signature of the function for the
# function's own (`u`), whichever the signature binds first.

class Same t
    fn same x y z -> r : x~u, y~u, z~t, r~Bool
    fn by_default x y z -> r : x~u, y~u, z~t, r~Bool
        x != y

instance Same Int
    fn same x y z
        x == y

instance Same (List e)
    fn same x y z
        z == z
