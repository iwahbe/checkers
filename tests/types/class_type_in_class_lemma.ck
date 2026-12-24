module class_type_in_class_lemma

# In a class's lemma, at an instance, the class's type read from the
# instance's function is the type the instance gives: `key x <= k` compares
# two of `Int`, and at `Twice s` two of `Keyed.Key s`.

class Keyed s
    type Key : Ord Key
    fn key x -> r : x~s, r~Key
    fn below x k -> r : x~s, k~Key, r~Bool
    lemma by_key x k : x~s, k~Key
        ensures below x k == (key x <= k)

record Box
    n~Int

instance Keyed Box
    type Key = Int
    fn key x
        x.n
    fn below x k
        x.n <= k

record Twice s
    of~s

instance Keyed (Twice s) : Keyed s
    type Key = Keyed.Key s
    fn key x
        Keyed.key x.of
    fn below x k
        Keyed.key x.of <= k
