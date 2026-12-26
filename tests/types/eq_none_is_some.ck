# Comparing an `Option` whose element type has no `Eq` with `None`: the
# `help:` names `is_some` for `!=` and `is_none` for `==`, with the side
# that isn't `None` as written.
module eq_none_is_some

import std.core (is_none, is_some)

record Handler
    run~(Int -> Int)

fn ne h -> r : h~Option Handler, r~Bool
    h != None

fn eq h -> r : h~Option Handler, r~Bool
    h == None

fn none_left h -> r : h~Option Handler, r~Bool
    None != h

fn applied hs -> r : hs~List Handler, r~Bool
    head hs == None

record Slot
    handler~Option Handler

fn field s -> r : s~Slot, r~Bool
    s.handler != None

# `None` reached through a name: the comparison names `n`, so no `help:`
# about `None`.
fn by_let h -> r : h~Option Handler, r~Bool
    let n = None
    h != n

fn head xs -> r : xs~List a, r~Option a
    match xs
        []     -> None
        x :: _ -> Some x
