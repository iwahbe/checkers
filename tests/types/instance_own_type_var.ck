module instance_own_type_var

# An instance's function with a type variable of its own is given that
# type's descriptor where it needs one, as an ordinary generic function is.

import std.string (debug)

class Measure t
    fn measure xs x -> n : xs~List u, x~t, n~Nat

instance Measure Int
    fn measure xs x
        Seq.len xs

class Show t
    fn show_with a x -> s : a~u, x~t, s~String

instance Show Int
    fn show_with a x
        debug a
