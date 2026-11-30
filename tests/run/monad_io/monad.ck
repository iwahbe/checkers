# The class, and a function generic over it.
module monad_io.monad

export class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b

instance Monad Option
    fn pure x
        Some x
    fn bind mx k
        match mx
            None   -> None
            Some x -> k x

# `f` at each element, in order.
export fn map_m f xs -> r : Monad m, f~(a -> m b), xs~List a, r~m (List b)
    match xs
        []        -> pure []
        x :: rest ->
            bind (f x) $ \y ->
                bind (map_m f rest) $ \ys ->
                    pure (y :: ys)
