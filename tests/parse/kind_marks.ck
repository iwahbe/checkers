module kind_marks

# A mark before an argument of a kind says how it is used.
enum Free f a : f~(+Type -> Type), a~Type
    Done x : x~a

record Two f g h
    : f~(+Type -> -Type -> Type), g~(+(Type -> Type) -> Type), h~(-Type -> Type)

# A class's header gives its parameter's kind, beside its clauses.
class Functor f : f~(+Type -> Type)
    fn fmap g xs -> ys : g~(a -> b), xs~f a, ys~f b

class Monad m : Applicative m, m~(+Type -> Type)
    fn bind x k -> r : x~m a, k~(a -> m b), r~m b

# Still a section, a sum and a negation.
fn others n -> r : n~Int, r~Int
    (+ n) 1 + (n + 1) + (-n)
