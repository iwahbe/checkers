module class_param_clause_names

# A clause's functions keep their class's names: `Chain.point` names
# nothing.

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point m
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

fn wrapped x -> r : Chain m, x~a, r~m a
    Chain.point x
