module class_param_clause_written

# A clause a function writes that another of its clauses holds is the
# same clause: `Point m` written beside `Chain m` is `Chain m`'s, so a
# fact about `point` through one is a fact about the other.

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point m
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b
    lemma left_id x k : x~a, k~(a -> m b)
        ensures chain (point x) k == k x

fn pointed x -> r : Point m, x~a, r~m a
    point x

fn same x k -> r : Chain m, Point m, x~a, k~(a -> m b), r~m b, r == k x
    have Chain.left_id x k
    chain (pointed x) k
