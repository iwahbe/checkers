module class_type_default_meets_base

# A default's base type whose own refinement depends on the class's function:
# proved at each instance that takes the default.
type Below k = n~Nat, n < k

class Limited s
    type Unit = U8 : u~Below (limit s)
    fn limit s -> n : s~ghost Type, n~Nat

instance Limited Bool
    fn limit s
        256

instance Limited Int
    fn limit s
        3
