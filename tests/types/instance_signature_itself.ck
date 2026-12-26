module instance_signature_itself

# An instance's function whose signature uses the class at the instance's own
# type: it needs its own signature, as `fn f n -> r : …, r == f n + 1` does.
class Bare t
    fn bare n -> r : n~Int, r~t

type Number = n~Int

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == the Number (bare n) + 1
        n
