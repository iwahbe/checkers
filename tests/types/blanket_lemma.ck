module blanket_lemma

# A class's lemma is proved once at a blanket instance, from its
# context's lemma; used at a type parameter with the context's clause, and
# at a known type.

class Measure a
    fn measure x -> n : x~a, n~Int
    lemma nonneg x : x~a
        ensures measure x >= 0

class Weigh a
    fn weight x -> n : x~a, n~Int
    lemma positive x : x~a
        ensures weight x > 0

instance Weigh a : Measure a
    fn weight x
        measure x + 1
    lemma positive x
        proof
            have Measure.nonneg x

record Rope
    len~Nat

instance Measure Rope
    fn measure r
        r.len

fn heavy x -> r : Measure a, x~a, r~Int, r > 0
    have Weigh.positive x
    weight x

check weight (Rope 4) == 5
