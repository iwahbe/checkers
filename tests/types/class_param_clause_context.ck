module class_param_clause_context

# An instance's context holds its clauses' classes: `Num a` gives `Zero a`,
# so `Zero (Pair a)` needs only `Num a`.

class Zero a
    fn zero -> r : r~a

class Num a : Zero a
    fn plus x y -> r : x~a, y~a, r~a

record Pair a
    left~a
    right~a

instance Zero (Pair a) : Num a
    fn zero
        Pair Zero.zero Zero.zero

instance Num (Pair a) : Num a
    fn plus p q
        Pair (Num.plus p.left q.left) (Num.plus p.right q.right)

instance Zero Int
    fn zero
        0

instance Num Int
    fn plus x y
        x + y

lemma plus_zero_pair
    ensures plus (Pair 1 2) zero == Pair 1 2
