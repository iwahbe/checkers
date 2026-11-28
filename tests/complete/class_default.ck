module class_default

# Inside a class's default: the class's functions and its parameters.
class Shape s
    fn sides x -> n : x~s, n~Nat
    fn is_polygon x -> b : x~s, b~Bool
        sides ‸
