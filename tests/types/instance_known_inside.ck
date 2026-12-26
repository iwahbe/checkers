module instance_known_inside

# A call whose instance is found from a later use, where the instance's
# function requires less than the class's: the class's type for the result
# isn't known of it where the class's precondition may not hold.

class Wrap a
    fn wrapped w x -> r : w~a, x~Int, x > 0, r~Option Nat

record Box
    v~Int

instance Wrap Box
    fn wrapped w x -> r : w~Box, x~Int, r~Option (n~Int, n == x)
        Some x

fn wrong x -> r : x~Int, r~Option Nat
    let f = \w -> wrapped w x
    f (Box 0)

fn right x -> r : x~Int, x >= 0, r~Option Nat
    let f = \w -> wrapped w x
    f (Box 0)
