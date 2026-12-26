module error_lambda

# A function given where a type has an error, or to what has one, has
# parameters of an error's type: nothing they are used for is reported.

record Held
    n~Int

fn takes f -> r : f~Missing, r~Int
    0

fn given -> r : r~Int
    takes (\x -> x.n)

fn returned -> r : r~Missing
    \x -> \(y, z) -> x.n

fn applied -> r : r~Int
    missing (\f -> f (\x -> x.n))
