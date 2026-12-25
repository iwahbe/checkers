module class_type_default_at_defaults

# What a class asks of a type's default is checked at the defaults of the
# class's other types it names: an instance giving one of those gives this
# type too.
class Split s
    type Item = Int
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn part x -> r : x~s, r~Part

instance Split Int
    fn part x
        [x]

instance Split Bool
    type Item = Bool
    type Part = List Bool
    fn part x
        [x]

instance Split String
    type Item = Bool
    fn part x
        [1]

# Wrong at that default too.
class Wrong s
    type Item = Bool
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn wrong x -> r : x~s, r~Part

# What it asks may be declared after it.
class Late s
    type Few = Nat : n~Int, small n
    fn few x -> r : x~s, r~Few

fn small n -> b : n~Int, b~Bool
    n < 5
