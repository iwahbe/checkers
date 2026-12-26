module instance_signature_context

# An instance with a context: its function's signature uses the class at the
# instance's own type, and one of the instance it is for.
class Bare t
    fn bare n -> r : n~Int, r~t

record Box a
    held~a

instance Bare (Box a) : Bare a
    transparent fn bare n
        Box (the a (Bare.bare n))

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == (the (Box Int) (bare n)).held + 1
        n

instance Bare (List a) : Bare a
    fn bare n -> r : n~Int, r~List a, len r == len (the (List a) (bare n)) + 1
        []
