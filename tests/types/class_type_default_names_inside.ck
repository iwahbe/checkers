module class_type_default_names_inside

# A refinement inside what a class asks is asked again of a default filled in
# with the type an instance gives.
class Based s
    type Item = Nat
    type Part = List Item : p~List Nat
    fn based x -> r : x~s, r~Part

instance Based Int
    fn based x
        []

instance Based Bool
    type Item = (n~Nat, n < 5)
    fn based x
        []

instance Based String
    type Item = Int
    fn based x
        []

class Equal s
    type Held = Nat
    type Item = Nat
    type Part = List Item : Seq Part, Seq.Elem Part == Held
    fn equal x -> r : x~s, r~Part

instance Equal Bool
    type Item = (n~Int, n >= 0)
    fn equal x
        []

instance Equal String
    type Item = Int
    fn equal x
        []
