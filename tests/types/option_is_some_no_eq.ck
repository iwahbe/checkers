# Whether an `Option` holds a value, for an element type with no `Eq`:
# `!= None` can't compare it, `is_some` can.
module option_is_some_no_eq

import std.core (is_none, is_some)

record Handler
    run~(Int -> Int)

fn found h -> r : h~Option Handler, r~Bool
    is_some h

fn missing h -> r : h~Option Handler, r~Bool
    is_none h

fn compared h -> r : h~Option Handler, r~Bool
    h != None

lemma found_holds_handler
    ensures found (Some (Handler (\x -> x)))
lemma missing_of_none
    ensures missing None
