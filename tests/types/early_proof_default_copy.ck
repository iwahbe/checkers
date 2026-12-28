module early_proof_default_copy

# `five` is proved before the module's end, for the value `x == five 1` needs.
# The instance's copy of `less`, proved in the class, is dropped after that:
# what was proved is still `five`, not `wrong`.

class Sized s
    fn size x -> n : x~s, n~Nat
    fn less x -> n : x~s, n~Nat, size x > 0
        size x - 1

instance Sized Bool
    fn size x
        1

fn five x -> r : x~Int, r~Int, r == 5
    5

fn uses x -> r : x~Int, x == five 1, r~Int
    x

fn wrong x -> r : x~Int, r~Int, r > x
    x
