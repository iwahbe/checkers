module eq_instance

# An instance's function is generic over the instance's type variables:
# one that compares them with `==` needs `Eq` of them in the instance's
# context, found at every use of the instance, as a generic function's
# clause is.

class Same t
    fn eq x y -> r : x~t, y~t, r~Bool

instance Same (List a) : Eq a
    fn eq x y
        x == y

instance Same (Option a) : Eq a
    fn eq x y
        x == y

fn direct f -> r : f~(Int -> Int), r~Bool
    Same.eq [f] [f]

fn generic x -> r : Eq a, x~a, r~Bool
    Same.eq (Some x) (Some x)

fn through_generic f -> r : f~(Int -> Int), r~Bool
    generic f

# Through a class clause: the dictionary is passed on.
fn by_clause x -> r : Same a, x~a, r~Bool
    Same.eq x x

fn through_clause f -> r : f~(Int -> Int), r~Bool
    by_clause [f]

# Allowed: values without functions.
fn numbers xs -> r : xs~List Int, r~Bool
    Same.eq xs xs and generic 3 and by_clause [Some "a"]
