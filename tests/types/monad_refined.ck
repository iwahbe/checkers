# A refinement inside a monad's type argument (§7.5) through `bind`: the
# continuation's parameter has it, the result is checked against it, and
# running the action gives it back.
module monad_refined

class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b

record IO a
    step~(Unit -> a)

instance Monad IO
    fn pure x
        IO (\_ -> x)
    fn bind mx k
        IO $ \u ->
            let x = mx.step u
            (k x).step u

fn run mx -> r : mx~IO a, r~a
    mx.step ()

fn digit -> r : r~IO (n~Nat, n < 10)
    pure 7

fn needs_digit n -> r : n~Nat, n < 10, r~Nat
    n

# The continuation knows `n < 10`.
fn through_bind -> r : r~IO Nat
    bind digit $ \n -> pure (needs_digit n)

# Running gives the refinement back.
fn through_run -> r : r~Nat, r < 10
    run digit

# Not from an action that doesn't promise it.
fn number -> r : r~IO Nat
    pure 12

fn unrefined -> r : r~IO Nat
    bind number $ \n -> pure (needs_digit n)

# The result keeps a refinement too.
fn next -> r : r~IO (n~Nat, n <= 10)
    bind digit $ \n -> pure (n + 1)

fn too_far -> r : r~IO (n~Nat, n < 10)
    bind digit $ \n -> pure (n + 1)

# In generic code too, at any monad.
fn doubled mx -> r : Monad m, mx~m (n~Nat, n < 10), r~m (n~Nat, n < 20)
    bind mx $ \n -> pure (n + n)
