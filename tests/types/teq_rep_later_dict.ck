module teq_rep_later_dict

# Each class of equal types written as one of them in every type, a
# dictionary's too: `a` and `Seq.Elem t`, where `Ord a`'s dictionary is
# bound before `Seq t`'s.
lemma clause_after xs : Ord a, Seq t, Seq.Elem t == a, xs~t
    ensures Seq.len xs == Seq.len xs

# The dictionary reaches the prover.
lemma total_after x y xs : x~a, y~a, Ord a, Seq t, Seq.Elem t == a, xs~t
    ensures Ord.le x y or Ord.le y x
    proof
        have Ord.total x y
