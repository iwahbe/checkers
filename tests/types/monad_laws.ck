# The prelude's `Monad`: each instance proves its laws, a law that fails
# is an error at the class's statement, and lemmas about any monad follow
# from the laws.
module monad_laws

# A value with a count of steps: `pure` takes none, `bind` adds them up.
record Counted a
    steps~Nat
    value~a

instance Monad Counted
    fn pure x
        Counted 0 x
    fn bind mx k
        let r = k mx.value
        Counted (mx.steps + r.steps) r.value

# Not a monad: `pure` takes a step.
record Clumsy a
    steps~Nat
    value~a

instance Monad Clumsy
    fn pure x
        Clumsy 1 x
    fn bind mx k
        let r = k mx.value
        Clumsy (mx.steps + r.steps) r.value

# From the laws alone, at any monad.
lemma pure_then x k h : Monad m, x~a, k~(a -> m b), h~(b -> m c)
    ensures bind (bind (pure x) k) h == bind (k x) h
    proof
        have Monad.left_id x k

# Not without them.
lemma no_law x k h : Monad m, x~a, k~(a -> m b), h~(b -> m c)
    ensures bind (bind (pure x) k) h == bind (k x) h

# Continuations equal at every value give equal binds.
lemma same_bind mx k : Monad m, mx~m Int, k~(Int -> m Int)
    ensures bind mx (\x -> k (x + 0)) == bind mx k
    proof
        have bind_ext mx (\x -> k (x + 0)) k

# The prelude's instances, used in proofs.
lemma option_none k : k~(Int -> Option Int)
    ensures bind None k == None

lemma list_pure x : x~Int
    ensures bind [x, x] (\y -> pure (y + 1)) == [x + 1, x + 1]
