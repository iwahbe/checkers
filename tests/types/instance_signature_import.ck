module instance_signature_import

# The class and a generic function are another module's.
import instance_signature_import.bare (Bare, next)

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == the Int (next n) + 1
        n
