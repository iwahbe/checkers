# The monad laws as a class's lemmas: each instance proves them, for a type
# holding a function too (in a proof, `==` compares functions by what they
# return), and an instance that breaks one is an error.
module monad_laws

class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b
    lemma left_id x k : x~a, k~(a -> m b)
        ensures k x == bind (pure x) k
    lemma right_id mx : mx~m a
        ensures bind mx (\x -> pure x) == mx
    lemma assoc mx k h : mx~m a, k~(a -> m b), h~(b -> m c)
        ensures bind (bind mx k) h == bind mx (\x -> bind (k x) h)

instance Monad Option
    fn pure x
        Some x
    fn bind mx k
        match mx
            None   -> None
            Some x -> k x

enum Outcome e a : e~Type, a~Type
    Fine x : x~a
    Bad x  : x~e

instance Monad (Outcome e)
    fn pure x
        Fine x
    fn bind mx k
        match mx
            Fine x -> k x
            Bad e  -> Bad e

record State s a
    step~(s -> (a, s))

instance Monad (State s)
    fn pure x
        State (\s -> (x, s))
    fn bind mx k
        State $ \s ->
            let (x, s) = mx.step s
            (k x).step s

record IO a
    step~(Unit -> a)

instance Monad IO
    fn pure x
        IO (\_ -> x)
    fn bind mx k
        IO $ \u ->
            let x = mx.step u
            (k x).step u

# From the laws alone, at any monad.
lemma pure_then x k h : Monad m, x~a, k~(a -> m b), h~(b -> m c)
    ensures bind (k x) h == bind (bind (pure x) k) h
    proof
        have Monad.left_id x k

# Not without the law.
lemma no_law x k h : Monad m, x~a, k~(a -> m b), h~(b -> m c)
    ensures bind (k x) h == bind (bind (pure x) k) h

# Not a monad: `pure` counts as a step.
enum Counted a : a~Type
    Steps n x : n~Nat, x~a

instance Monad Counted
    fn pure x
        Steps 1 x
    fn bind mx k
        match mx
            Steps n x ->
                match k x
                    Steps j y -> Steps (n + j) y
