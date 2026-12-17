module class_param_clause_missing

# An instance of a class with a clause on its parameter needs the clause's
# instance at its type.

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point m
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

record Box a
    item~a

instance Chain Box
    fn chain b k
        k b.item
