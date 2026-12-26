module class_type_eq_default

# A default that doesn't meet the class's equation for every type an
# instance may give: reported in the class, not at an instance taking it.
class Bundle s
    type Item
    type Part = List Int : Bundle Part, Bundle.Item Part == Item
    fn items x -> r : x~s, r~List Item

instance Bundle (List a)
    type Item = a
    type Part = List a
    fn items x
        x

instance Bundle Bool
    type Item = Bool
    fn items x
        [x]
