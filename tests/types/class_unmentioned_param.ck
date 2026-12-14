module class_unmentioned_param

# A class's function or lemma whose parameters' types don't mention the
# class's parameter: a use couldn't tell which instance it means. One
# error, at the member; its own uses of the class aren't reported again.

class Zips f
    fn pure x -> r : x~a, r~f a
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    lemma by_calls g x y : g~(a -> b -> c), x~a, y~b
        ensures map2 g (pure x) (pure y) == pure (g x y)
    fn by_default x y -> r : x~a, y~b, r~Bool
        map2 (\u v -> True) (pure x) (pure y) == pure True
    lemma by_one x : x~a
        ensures pure x == pure x
    fn arity -> n : n~Int

class Sized t
    fn size x -> n : x~t, n~Int
    fn zero -> n : n~Int
