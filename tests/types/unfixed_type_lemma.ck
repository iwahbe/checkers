module unfixed_type_lemma

# A type nothing in a lemma's statement fixes (the error type of
# `\v -> Ok v`) may be any type, and is one type: the statement its proof
# proves is the one `have` gives, so the induction goes through.

import std.list

lemma by_have vs : vs~List Int
    ensures list.length (list.map (\v -> Ok v) vs) == list.length vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have by_have rest

lemma by_let vs : vs~List Int
    let ok = \v -> Ok v
    ensures list.length (list.map ok vs) == list.length vs
    proof
        match vs
            []        -> auto
            _ :: rest -> have by_let rest
