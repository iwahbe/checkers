module error_instance_clause

# An instance without the instance its class's clause needs: a lemma that
# reaches it is set aside.

class Base s
    fn base x -> n : x~s, n~Int

class Derived s : Base s
    fn derived x -> n : x~s, n~Int

instance Derived Int
    fn derived x
        x

fn through x -> r : Derived s, x~s, r~Int
    base x

lemma by_clause
    ensures through 1 == 1
