module instance_signature_default

# An instance's function whose signature uses the class's default, which the
# instance takes, and which uses that function.
class Bare t
    fn bare n -> r : n~Int, r~t
    fn twice n -> r : n~Int, r~t, r == bare n
        bare n

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == the Int (twice n) + 1
        n
