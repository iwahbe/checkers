# One lambda written in a body and in a specification is one function: a
# fact about a call given one is a fact about a call given the other.
module same_lambda_spec_body

import std.collection.list

enum Kind
    Flag
    Count

fn joined ks -> r : ks~List Kind, r~Option Kind
    if list.all (\k -> k == Flag) ks then Some Flag else None

lemma all_flags ks : ks~List Kind, joined ks == Some Flag
    ensures list.all (\x -> x == Flag) ks
