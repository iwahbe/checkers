module class_own_var_clause

# A class's function's own type variable (`u`) is any type a call gives:
# a clause it needs goes in the class's signature of the function, not in
# an instance's context.

class Pick t
    fn pick x y z -> r : x~u, y~u, z~t, r~u

instance Pick Int
    fn pick x y z
        if le x y then x else y
