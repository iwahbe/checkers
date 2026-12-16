module default_have_class_lemma

# A default that brings in its class's lemma with `have`: at an instance
# taking it, the lemma is the instance's own, not one through the
# instance's dictionary, which holds the default itself.
class Count s
    fn count xs -> n : xs~s, n~Nat
    lemma count_small xs : xs~s
        ensures count xs < 10
    fn small xs -> r : xs~s, r~Bool, r
        have count_small xs
        count xs < 10

instance Count Bool
    fn count b
        if b then 1 else 0

lemma small_by_default
    ensures small True
