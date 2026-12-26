module class_type_default_at_defaults

import class_type_default_at_defaults.lib (Kept)

# What a class asks of a type's default is checked at the defaults of the
# class's other types it names, and again at an instance taking it that gives
# one of those.
class Split s
    type Item = Int
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn part x -> r : x~s, r~Part

instance Split Int
    fn part x
        [x]

instance Split Bool
    type Item = Int
    fn part x
        [1]

instance Split String
    type Item = Bool
    fn part x
        [1]

instance Split ()
    type Item = Nat
    fn part x
        [1]

# Giving both, only what is given is checked.
instance Split (List a)
    type Item = Bool
    type Part = List Bool
    fn part x
        [True]

# Wrong at that default too: an error in the class, and none at an instance
# whose type fits.
class Wrong s
    type Item = Bool
    type Part = List Int : Seq Part, Seq.Elem Part == Item
    fn wrong x -> r : x~s, r~Part

instance Wrong Bool
    fn wrong x
        [1]

instance Wrong Int
    type Item = Int
    fn wrong x
        [1]

# A base type, one with a refinement, and a predicate.
class Based s
    type Item = Int
    type Part = List Int : p~List Item
    fn based x -> r : x~s, r~Part

instance Based Int
    type Item = String
    fn based x
        []

instance Kept Int
    type Item = Bool
    fn kept x
        3

instance Kept Bool
    fn kept x
        3

# What it asks may be declared after it.
class Late s
    type Few = Nat : n~Int, tiny n
    fn few x -> r : x~s, r~Few

fn tiny n -> b : n~Int, b~Bool
    n < 5
