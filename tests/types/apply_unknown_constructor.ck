# One class function's call as another's argument, with nothing outside
# the call giving its type: `?f ?a` and `?g a` are made equal part by part,
# and the later argument `k` fixes the type constructor.
module apply_unknown_constructor

class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b
    lemma left_id x k : x~a, k~(a -> m b)
        ensures bind (pure x) k == k x

fn by_let x k -> r : Monad m, x~a, k~(a -> m b), r~m b
    let y = bind (pure x) k
    y
