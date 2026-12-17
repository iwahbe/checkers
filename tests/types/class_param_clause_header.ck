module class_param_clause_header

# A clause on a class's parameter is a class applied to the class's
# parameters.

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point (List m)
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b
