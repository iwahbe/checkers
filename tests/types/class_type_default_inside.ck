module class_type_default_inside

# A refinement inside what a class asks of a type's default is asked of it
# once: in the class, and again only at an instance giving a type it names.
class Based s
    type Item = Int
    type Part = List Int : p~List Nat
    fn based x -> r : x~s, r~Part

instance Based Int
    fn based x
        []

instance Based Bool
    fn based x
        []

class Again s
    type Item = Int
    type Part = List Int : p~List Item
    fn again x -> r : x~s, r~Part

instance Again Int
    fn again x
        [x]

instance Again Bool
    type Item = Nat
    fn again x
        []

instance Again String
    type Item = (n~Int, n < 5 or n >= 5)
    fn again x
        [1]

class Equal s
    type Item = Int
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn equal x -> r : x~s, r~Part

instance Equal Bool
    type Item = Nat
    fn equal x
        []

instance Equal String
    type Item = (n~Int, n < 5 or n >= 5)
    fn equal x
        [1]
