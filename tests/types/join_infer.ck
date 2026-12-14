module join_infer

# The types of the futures given to `join` are inferred: `futures ?ts`
# against a tuple of futures picks `ts` arm by arm (#659).

import std.future (Future)
import std.future
import std.io (Io)

fn one a -> r : a~Future Nat, r~Io Nat
    future.join a

fn three a b c -> r : a~Future Nat, b~Future String, c~Future Int, r~Io (Nat, String, Int)
    future.join (a, b, c)

fn sum a b -> r : a~Future Nat, b~Future Nat, r~Io Nat
    do
        (x, y) <- future.join (a, b)
        pure (x + y)

# Not futures: nothing for `ts` to be.
fn not_futures n -> r : n~Nat, r~Io Nat
    do
        (x, y) <- future.join (n, n)
        pure x
