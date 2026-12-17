module class_param_constructor

# A class's parameter that is a type constructor, taken explicitly at its
# kind (`f~ghost (Type -> Type)`): a use passes the type constructor, so a
# law built only from the class's functions tells its instance. `the`
# gives each `point` its type.

class Pointed f
    fn point x -> r : x~a, r~f a
    fn zip2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c
    lemma zip2_point f g x y : f~ghost (Type -> Type), g~(a -> b -> c), x~a, y~b
        ensures zip2 g (the (f a) (point x)) (the (f b) (point y)) == point (g x y)

instance Pointed Option
    fn point x
        Some x
    fn zip2 g fa fb
        match (fa, fb)
            (Some a, Some b) -> Some (g a b)
            _                -> None

fn both g x y -> r : Pointed f, g~(a -> b -> c), x~a, y~b, r~f c, r == point (g x y)
    let r = zip2 g (point x) (point y)
    have zip2_point f g x y
    r

fn at_option x y -> r : x~Int, y~Int, r~Option Int, r == Some (x + y)
    have zip2_point Option (\a b -> a + b) x y
    zip2 (\a b -> a + b) (Some x) (Some y)
