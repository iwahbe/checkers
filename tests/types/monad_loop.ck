# A loop in a type that holds a function: the recursive call is in the
# continuation given to `bind`. Total when a parameter gets smaller;
# reading until a value says to stop needs `partial` (§5.3).
module monad_loop

record IO a
    step~(Unit -> a)

fn pure x -> r : x~a, r~IO a
    IO (\_ -> x)

fn bind mx k -> r : mx~IO a, k~(a -> IO b), r~IO b
    IO $ \u ->
        let x = mx.step u
        (k x).step u

fn bounded n next -> r : n~Nat, next~IO Bool, r~IO Unit
    if n == 0
        pure ()
    else
        bind next $ \more -> if more then bounded (n - 1) next else pure ()

fn unbounded next -> r : next~IO Bool, r~IO Unit
    bind next $ \more -> if more then unbounded next else pure ()

partial fn marked next -> r : next~IO Bool, r~IO Unit
    bind next $ \more -> if more then marked next else pure ()
