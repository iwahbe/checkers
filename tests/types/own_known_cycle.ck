module own_known_cycle

# A constant whose value needs itself, through the bodies of two functions,
# only on arguments it doesn't call them with. It is an error even so, and
# the only one: `by_constant` isn't asked to prove `LIMIT`, unknown, a `Nat`.

import std.collection.array

let LIMIT = outer 6

fn outer k -> r : k~Nat, r~Int
    inner k

fn inner k -> r : k~Nat, r~Int
    if k > 100 then LIMIT else count (array.repeat k 7) 7 - 2

fn by_constant k -> r : k~Int, r~Nat
    if k < 0 then LIMIT else 0
