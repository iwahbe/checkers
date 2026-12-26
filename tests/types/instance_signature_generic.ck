module instance_signature_generic

# An instance's function whose signature gives the instance to a generic
# function that uses it: with a clause, or through a superclass.
class Base t
    fn base n -> r : n~Int, r~t

class Bare t : Base t
    fn bare n -> r : n~Int, r~t

fn by_clause n -> r : Base t, n~Int, r~t
    base n

fn by_superclass n -> r : Bare t, n~Int, r~t
    base n

instance Base Int
    fn base n -> r : n~Int, r~Int, r == the Int (by_clause n) + 1
        n

instance Bare Int
    fn bare n
        n

instance Base Bool
    fn base n -> r : n~Int, r~Bool, r != the Bool (by_superclass n)
        True

instance Bare Bool
    fn bare n
        True
