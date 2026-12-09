module class_param_by_value

# A lemma of a class of a type constructor that takes the values its
# statement builds as parameters, so their types mention the class's
# parameter: it checks, and an instance proves it.

class Zips f
    fn pure x -> r : x~a, r~f a
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    lemma by_value g x y px py : g~(a -> b -> c), x~a, y~b, px~f a, py~f b, px == pure x, py == pure y
        ensures map2 g px py == pure (g x y)

instance Zips Option
    fn pure x
        Some x
    fn map2 g fa fb
        match (fa, fb)
            (Some a, Some b) -> Some (g a b)
            _                -> None

fn use_it x y -> r : x~Int, y~Int, r~Bool, r == True
    map2 (\a b -> a + b) (Some x) (Some y) == pure (x + y)
