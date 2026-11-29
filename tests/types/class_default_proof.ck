module class_default_proof

# A default's postcondition is proved once, in the class, from the class's
# signatures; generic code relies on it, and on nothing more.

class Sized s
    fn size x -> n : x~s, n~Nat
    fn is_empty x -> b : x~s, b~Bool, b implies size x == 0
        size x == 0

fn wrong x -> b : Sized s, x~s, b~Bool, b implies Sized.size x == 1
    is_empty x
