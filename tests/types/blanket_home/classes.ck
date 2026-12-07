module blanket_home.classes

export class Monad m
    fn wrap x -> r : x~a, r~m a
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

export class Applicative f
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c

instance Applicative m : Monad m
    fn map2 g ma mb
        chain ma (\a -> chain mb (\b -> wrap (g a b)))

export record Box a
    item~a

instance Monad Box
    fn wrap x
        Box x
    fn chain mx k
        k mx.item
