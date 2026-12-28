module type_eq_class_fn_param

# A class's function's signature is a signature: a parameter's type's
# equation is not asked where the class is declared, holds in an
# instance's function's body, and is asked at each call through the class.

record Same a b : a == b
    tag~Int

class C t
    fn f ps x -> r : ps~List (Same t b), x~t, r~b

instance C Int
    fn f ps x -> r : ps~List (Same Int b), x~Int, r~b
        x

fn by_class x -> r : x~Int, r~Int
    f [Same 0] x

lemma by_class_keeps_argument
    ensures by_class 7 == 7

fn as_bool x -> r : x~Int, r~Bool
    f [] x
