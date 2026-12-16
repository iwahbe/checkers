module operator_later_type

# An operator whose operands' type is decided after it: a lambda's
# parameter, its type given by the lambda's use.

record V
    x~Int

instance Add V
    fn add a b
        V (a.x + b.x)

instance Neg V
    fn neg a
        V (0 - a.x)

instance Ord V
    fn le a b
        a.x <= b.x

fn by_add v -> r : v~V, r~V
    let f = \p -> p + p
    f v

fn by_ord v w -> r : v~V, w~V, r~Bool
    let f = \p q -> p < q
    f v w

fn by_neg v -> r : v~V, r~V
    let f = \p -> -p
    f v

fn by_number n -> r : n~Int, r~Int
    let f = \p -> p + p
    f n

lemma by_add_holds
    ensures (by_add (V 2)).x == 4
lemma by_ord_holds
    ensures by_ord (V 1) (V 2)
lemma by_ord_2
    ensures not (by_ord (V 2) (V 2))
lemma by_neg_holds
    ensures (by_neg (V 2)).x == -2
lemma by_number_holds
    ensures by_number 3 == 6

fn no_instance v -> r : v~V, r~V
    let f = \p -> p * p
    f v
