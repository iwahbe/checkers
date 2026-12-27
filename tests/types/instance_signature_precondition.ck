module instance_signature_precondition

# An instance's function whose precondition uses the class at the instance's
# own type.
class Bare t
    fn bare n -> r : n~Int, r~t

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r != the Int (bare n)
        n

instance Bare Bool
    fn bare n -> r : n~Int, r~(b~Bool, b != the Bool (bare n))
        n == 0
