module class_default_post

# A default's postcondition that doesn't follow from the class's signatures
# is reported once, in the class, not at each instance that takes it.

class Sized s
    fn size x -> n : x~s, n~Nat
    fn is_empty x -> b : x~s, b~Bool, b implies size x == 1
        size x == 0

instance Sized Bool
    fn size x
        0

instance Sized Int
    fn size x
        1
