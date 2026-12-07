module teq_rep_later_dict

# A class of equal types whose representative is a class's type read from
# a dictionary bound after a local whose type the class's members are in:
# `a`, in `Ord a`'s type, is written `Seq.Elem t` from `Seq t`'s
# dictionary, bound after it.
lemma clause_after xs : Ord a, Seq t, Seq.Elem t == a, xs~t
    ensures Seq.len xs == Seq.len xs
