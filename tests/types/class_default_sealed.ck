module class_default_sealed

# A default an instance takes from another module's class is known by its
# signature, also in the instance's module, unless the class marks it
# `transparent`.

import class_default_lib (Measure, double, triple)

record Len
    n~Nat

instance Measure Len
    fn size x
        x.n

lemma by_sealed x : x~Len
    ensures double x == 2 * x.n

lemma by_transparent x : x~Len
    ensures triple x == 3 * x.n

lemma double_at_len
    ensures double (Len 4) == 8
