module instance_signature_function

# An instance's function whose signature uses a function that uses the
# instance: assuming what `bare` promises, `direct` would call itself, and so
# would `given`, which gives the instance to another function.
class Bare t
    fn bare n -> r : n~Int, r~t

fn direct n -> r : n~Int, r~Int
    the Int (bare n)

instance Bare Int
    fn bare n -> r : n~Int, r~Int, r == direct n + 1
        n

fn next n -> r : Bare t, n~Int, r~t
    bare n

fn given n -> r : n~Int, r~Bool
    next n

instance Bare Bool
    fn bare n -> r : n~Int, r~Bool, r != given n
        True
