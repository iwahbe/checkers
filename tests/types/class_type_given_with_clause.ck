module class_type_given_with_clause

# The type an instance gives mentions a function (`fits`) that has a clause
# of the class itself: it is still known in the module's signatures.

class Keyed s
    type Key : Ord Key
    fn key x -> r : x~s, r~Key

record Box
    n~Int

fn fits x y -> r : Keyed s, x~Int, y~s, r~Bool, r
    True

lemma key_is x k : x~Box, k~Int, k == x.n
    ensures key x <= k

instance Keyed Box
    type Key = (x~Int, fits x (Box 3))
    fn key x
        x.n
