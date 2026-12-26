# A class's type's predicate holds of its values where the class's functions
# name a header's class's type.
module header_class_type_predicate

class Has s
    type Elem

class Low s : Has s
    type Big : b~Big, size (whole s b) > 0
    fn size x -> r : x~s, r~Int
    fn big x -> r : x~Has.Elem s, r~Big
    fn whole s b -> r : s~ghost Type, b~Big, r~s

fn positive x -> r : Low s, x~Has.Elem s, r~s, size r > 0
    whole s (big x)

fn wrong x -> r : Low s, x~Has.Elem s, r~s, size r > 1
    whole s (big x)
