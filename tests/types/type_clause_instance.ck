module type_clause_instance

# An instance whose head mentions a type with a class clause in its header
# has the clause implied in its context, and its functions have it too.

record Packed s : Seq s
    items~s

class Sized t
    fn sized x -> n : x~t, n~Nat

instance Sized (Packed s)
    fn sized x
        Seq.len x.items

fn total p -> n : p~Packed s, n~Nat
    Sized.sized p

lemma sized_packed
    ensures Sized.sized (Packed [1, 2, 3]) == 3
lemma total_packed
    ensures total (Packed "ab") == 2
