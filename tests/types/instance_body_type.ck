module instance_body_type

# A type in the body of an instance's function that uses the class at the
# instance's own type, as a call of it does.
class Bare t
    fn bare n -> r : n~Int, r~t

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == n + 1
        have n~(k~Int, the Int (Bare.bare k) == k)
        n
