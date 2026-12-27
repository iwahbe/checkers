module value_signature_class

# A class's function used as a value is its instance's, with its signature.
class Bare t
    fn bare x n -> r : x~t, n~Int, r~Int

fn apply f n -> r : f~(Int -> Int), n~Int, r~Int
    f n

fn by_int n -> r : n~Int, r~Int
    apply (bare 0) n

instance Bare Int
    fn bare x n -> r : x~Int, n~Int, r~Int, by_int n == by_int n
        n

# Given to an instance of the class, by a function used as a value.
fn next x n -> r : Bare t, x~t, n~Int, r~Int
    bare x n

fn by_bool n -> r : n~Int, r~Int
    apply (next True) n

instance Bare Bool
    fn bare x n -> r : x~Bool, n~Int, r~Int, by_bool n == by_bool n
        n
