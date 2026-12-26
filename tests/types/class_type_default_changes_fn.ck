module class_type_default_changes_fn

# A function's default, checked with `Part` as `List Int`, isn't for an
# instance whose `Item` makes it another type.
class Split s
    type Item = Int
    type Part = List Item
    fn part x -> r : x~s, r~Part
        [-1]

instance Split Int

instance Split Bool
    type Item = Nat

instance Split String
    type Part = List Nat

# Of a type without a default, it is for every instance.
class Open s
    type Item
    type Held = Option Item
    fn item x -> r : x~s, r~Item
    fn held x -> r : x~s, r~Held
        Some (item x)

instance Open Bool
    type Item = Nat
    fn item x
        1
