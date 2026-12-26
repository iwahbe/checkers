module instance_signature_of_function

# A function whose signature uses the instance whose function returns it.
class Bare t
    fn bare n -> r : n~Int, r~t

fn above n -> r : n~Int, r~Int, r == the Int (bare n) + 1
    n

instance Bare Int
    fn bare n
        above n
