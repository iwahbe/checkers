module class_type_names

# Inside its class, a class's type is named alone: in another's default,
# filled in or not, and in a signature.
class Split s
    type Item = Int
    type Other
    type Part = (Item, Other)
    fn part x -> r : x~s, r~Part
