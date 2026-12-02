module instance_own

# An instance may add `own` to a parameter the class takes without it: its
# body then uses it exactly once, and at the instance it may be given a
# resource (through the class it may not). Not inside a parameter's type,
# nor on the result.

import std.files (File)

class Chain m
    fn give x -> r : x~a, r~m a
    fn after mx k -> r : mx~m a, k~(a -> m b), r~m b
    fn wrap f -> r : f~(Unit -> a), r~(Unit -> m a)

record Box a
    value~a

instance Chain Box
    fn give x
        Box x
    fn after mx k -> r : mx~Box a, k~own (a -> Box b), r~Box b
        k mx.value
    fn wrap f
        \u -> Box (f u)

# At the instance and through a clause, any function may be given.
fn double x -> r : x~Int, r~Box Int
    give (x * 2)

fn twice mx -> r : mx~Box Int, r~Box Int
    after (after mx double) double

fn generic mx -> r : Chain m, mx~m Int, r~m Int
    after mx (\x -> give (x + 1))

record Twice a
    value~a

# Called twice: not once.
instance Chain Twice
    fn give x
        Twice x
    fn after mx k -> r : mx~Twice a, k~own (a -> Twice b), r~Twice b
        let _ = k mx.value
        k mx.value
    fn wrap f
        \u -> Twice (f u)

record Kept a
    value~a

# `own` on a parameter that isn't a function, allowed; on the result, not.
instance Chain Kept
    fn give x -> r : x~own a, r~Kept a
        Kept x
    fn after mx k
        k mx.value
    fn wrap f -> r : f~(Unit -> a), r~own (Unit -> Kept a)
        \u -> Kept (f u)

# At `Kept`, `give` may be given a resource; through a clause, not.
fn kept f -> r : f~File, r~Kept File
    give f

fn through f -> r : Chain m, f~File, r~m File
    give f
