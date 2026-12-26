module instance_signature_type

# A type an instance gives whose condition uses a function of the instance
# whose signature needs the type.
class Keyed s
    type Key
    fn key x -> r : x~s, r~Key
    fn plain x -> r : x~s, r~Int

record Box
    n~Int

instance Keyed Box
    type Key = (k~Int, k != plain (Box 3))
    fn key x
        x.n
    fn plain x -> r : x~Box, r~Int, r == key x
        x.n
