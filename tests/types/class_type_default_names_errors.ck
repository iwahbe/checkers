module class_type_default_names_errors

import class_type_default_names_errors.lib (Far)

record Sorted a : Ord a
    items~List a

# The default itself, with the type an instance gives.
class Clause s
    type Item = Int
    type Part = Sorted Item
    type Outer = List Part
    fn clause x -> r : x~s, r~Outer

instance Clause Bool
    type Item = Int -> Bool
    fn clause x
        []

# What the class asks of it, through another default.
class Asked s
    type Item = Int
    type Part = List Item : Ord Part
    type Few = Item : n~Int, small n
    fn asked x -> r : x~s, r~Part

fn small n -> b : n~Int, b~Bool
    n < 5 or n >= 5

instance Asked Bool
    type Item = Int -> Bool
    fn asked x
        []

instance Asked Int
    type Item = Nat
    fn asked x
        [1]

# In the class: at its default, and for any instance's.
class Never s
    type Item
    type Part = Sorted Item
    fn never x -> r : x~s, r~Part

# An error in one leaves those naming it with it.
class Follows s
    type Item = Missing
    type Part = List Item
    type Same = Item
    fn follows x -> r : x~s, r~Part, x~Same

instance Follows Int
    fn follows x
        [x]

class Fine s
    type Item = Int
    type Part = List Item
    fn fine x -> r : x~s, r~Part

instance Fine Bool
    type Item = Misspelt
    fn fine x
        [x]

instance Far Bool
    type Item = Int -> Bool
    fn far x
        []
