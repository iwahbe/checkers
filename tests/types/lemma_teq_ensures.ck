# A lemma's type equation holds in its statement, as in its proof and in a
# function's postcondition: `list.keys` takes the list of `xs`'s elements,
# which are pairs.
module lemma_teq_ensures

import std.collection.list

fn keys_of xs -> r : Seq t, Seq.Elem t == (k, v), xs~t, r~List k
    list.keys (list.from xs)

lemma by_equation xs : Seq t, Seq.Elem t == (k, v), xs~t
    ensures list.keys (list.from xs) == keys_of xs
    proof
        auto
