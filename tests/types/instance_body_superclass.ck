module instance_body_superclass

# An instance's function that gives a function the instance of a subclass,
# which uses the superclass's function: recursion through both.
class Base t
    fn base n -> r : n~Int, r~t

class Bare t : Base t
    fn bare n -> r : n~Int, r~t

fn next n -> r : Bare t, n~Int, r~t
    base n

instance Base Int
    fn base n
        next n

instance Bare Int
    fn bare n
        n
