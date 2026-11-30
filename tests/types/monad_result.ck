# A class over a type constructor of one parameter (M25) at `Result`, a
# type constructor of two: an instance leaves the last parameters off, and
# `Result`'s last is the error, so `Result` with its error fixed is none.
module monad_result

class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b

# Short of two parameters.
instance Monad Result
    fn pure x
        Ok x
    fn bind mx k
        match mx
            Ok x  -> k x
            Err e -> Err e

# An alias can't put the parameters the other way round.
type Failing e a = Result a e

class Chain m
    fn unit x -> r : x~a, r~m a
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

# Short of one: the value's type is fixed, and `chain` goes on from an error.
instance Chain (Result v)
    fn unit x
        Err x
    fn chain mx k
        match mx
            Ok x  -> Ok x
            Err e -> k e

fn retry e -> r : e~String, r~Result Int Int
    Err 404

check chain (Err "missing") retry == Err 404
check chain (Ok 1) retry == Ok 1
