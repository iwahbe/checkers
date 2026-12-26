# The types a class's default relies on.
module named_default_type

class C t
    type K = Int
    fn give x -> r : x~t, r~K
        1

enum K
    A

instance C Int
    type K = Bool
