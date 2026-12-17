module class_type_eq_instance

# An instance whose types don't meet its class's type equation.
class Bundle s
    type Item
    type Part : Bundle Part, Bundle.Item Part == Item
    fn items x -> r : x~s, r~List Item

instance Bundle (List a)
    type Item = a
    type Part = List a
    fn items x
        x

export record Box
    n~Int

instance Bundle Box
    type Item = Bool
    type Part = List Int
    fn items x
        []
