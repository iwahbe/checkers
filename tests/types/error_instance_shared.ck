module error_instance_shared

# An unknown name is reported once, at its first use; each instance using
# it has the error, and a lemma that reaches either is set aside.

class Sized s
    fn size x -> n : x~s, n~Int

instance Sized Int
    fn size x
        missing

instance Sized (List a)
    fn size x
        missing

lemma first
    ensures size 1 == 1

lemma second
    ensures size [1] == 1

lemma neither
    ensures 1 == 2
