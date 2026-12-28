# `is_some` and `is_none` say which constructor an `Option` is, so a
# `match` on it in a proof gives their values; they need no `Eq` of
# what it holds.
module option_is_some

import std.core (is_none, is_some)

lemma some_not_none o : o~Option a
    ensures is_some o == not (is_none o)
    proof
        match o
            Some _ -> auto
            None   -> auto

lemma by_constructor x : x~a
    ensures is_some (Some x) and is_none (the (Option a) None)

fn get o -> r : o~Option Int, is_some o, r~Int
    match o
        Some x -> x
        None   -> 0

fn some_get o -> r : o~Option Int, r~Int
    if is_some o then get o else 0

fn wrong o -> r : o~Option Int, r~Int
    if is_none o then get o else 0
