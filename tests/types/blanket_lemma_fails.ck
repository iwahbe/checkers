module blanket_lemma_fails

# A blanket instance whose lemma doesn't follow from its context's.

class Measure a
    fn measure x -> n : x~a, n~Int

class Weigh a
    fn weight x -> n : x~a, n~Int
    lemma positive x : x~a
        ensures weight x > 0

instance Weigh a : Measure a
    fn weight x
        measure x + 1
