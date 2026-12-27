module instance_signature_constant

# A constant and a type that need themselves through an instance.
class Bare t
    fn bare n -> r : n~Int, r~t

let ZERO = the Int (bare 0)

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == ZERO + 1
        1

type Other = b~Bool, b == the Bool (bare 0)

instance Bare Bool
    fn bare n -> r : n~Int, r~Other
        True
