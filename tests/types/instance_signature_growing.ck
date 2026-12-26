module instance_signature_growing

# A signature that uses its own function through its instance, at another
# argument each time.
class Bare t
    fn bare n -> r : n~Int, r~t

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == bare (n + 1)
        0

fn use n -> r : n~Int, r~Int
    bare n
