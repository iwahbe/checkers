module class_type_eq_side

# A type equation on a class's type relates the class's types.
class Bundle s
    type Item
    type Part : Bundle Part, List Item == Item
    fn items x -> r : x~s, r~List Item
