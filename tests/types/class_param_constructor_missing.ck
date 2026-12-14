module class_param_constructor_missing

# A use of a member that takes its class's type constructor explicitly,
# without passing it.

class Pointed f
    fn point x -> r : x~a, r~f a
    lemma point_eq f x : f~ghost (Type -> Type), x~a
        ensures the (f a) (point x) == point x

fn by_value x -> r : x~Int, r~Option Int, r == point x
    have point_eq x
    point x

instance Pointed Option
    fn point x
        Some x
