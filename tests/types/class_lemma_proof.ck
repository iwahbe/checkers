module class_lemma_proof

# A class's lemma has no proof: each instance proves it, or Z3 does. The
# class is kept, so its instances are still checked.

class Sized s
    fn size x -> n : x~s, n~Int
    lemma nonneg x : x~s
        ensures size x >= 0
        proof
            ()

instance Sized Int
    fn size x
        x > 0
