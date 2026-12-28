module spec_eq_literal_class_types

# A number literal of one of a class's types (`Elem`), its dictionary not
# found yet, says nothing of another (`Part`): `[]` is a `Part`.
class Pick s
    type Elem
    type Part
    fn pick p xs -> r : p~(Elem -> Bool), xs~s, r~Part

instance Pick (List a)
    type Elem = a
    type Part = List a
    fn pick p xs
        xs

lemma none_picked xs : xs~List Nat
    ensures xs == [] implies pick (\x -> x == 0) xs == []
