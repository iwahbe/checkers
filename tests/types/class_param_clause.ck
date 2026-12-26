module class_param_clause

# A clause on a class's parameter: `Chain m` holds `Point m`, so a
# function with only `Chain m` may use `point`, and a class's lemma may
# relate the two classes' functions.

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point m
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b
    lemma left_id x k : x~a, k~(a -> m b)
        ensures chain (point x) k == k x

instance Point Option
    fn point x
        Some x

instance Chain Option
    fn chain mx k
        match mx
            None   -> None
            Some x -> k x

fn twice x -> r : Chain m, x~a, r~m (a, a)
    chain (point x) (\y -> point (y, y))

fn then_is x k -> r : Chain m, x~a, k~(a -> m b), r~m b, r == k x
    have Chain.left_id x k
    chain (point x) k

lemma twice_pairs
    ensures twice 1 == Some (1, 1)
