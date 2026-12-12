# The element at a position of a mapped list, and a list split at the
# element at a position, follow from lemmas in `std.collection.list` for any types.
module list_drop_head

import std.collection.list

lemma at_mapped f k xs : f~(a -> b), k~Nat, xs~List a
    ensures list.head (list.drop k (list.map f xs)) == fmap f (list.head (list.drop k xs))
    proof
        have list.head_drop_map f k xs

lemma at_mapped_some f k xs x : f~(a -> b), k~Nat, xs~List a, x~a, list.head (list.drop k xs) == Some x
    ensures list.head (list.drop k (list.map f xs)) == Some (f x)
    proof
        have list.head_drop_map f k xs

lemma split_at k xs x : k~Nat, xs~List a, x~a, list.head (list.drop k xs) == Some x
    ensures list.drop k xs == x :: list.drop (k + 1) xs
    proof
        have list.drop_cons_head k xs x
