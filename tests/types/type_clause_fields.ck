module type_clause_fields

# A class clause in a type's header holds in its fields: a field's
# refinement may use the class, and that refinement is known where a value
# of the type is taken apart.

record NonEmpty s : Seq s
    items~s, Seq.len items > 0

fn count p -> n : p~NonEmpty s, n~Nat, n > 0
    Seq.len p.items

lemma count_of_non_empty
    ensures count (NonEmpty [1, 2]) == 2
