module class_type_default_names

import class_type_default_names.lib (Far, far)

# A class's default for a type names the class's other types, in any order:
# at each instance, the instance's own.
class Split s
    type Part = List Item : Seq Part, Seq.Elem Part == Item
    type Item = Int
    fn part x -> r : x~s, r~Part

instance Split Int
    fn part x
        [x]

instance Split Bool
    type Item = Nat
    fn part x
        [1]

fn ints x -> r : x~Int, r~List Int
    part x

fn nats x -> r : x~Bool, r~List Nat
    part x

# One without a default is any instance's.
record Kept a : Ord a
    value~a

class Open s
    type Item : Ord Item
    type Held = Kept Item
    fn item x -> r : x~s, r~Item
    fn held x -> r : x~s, r~Held
        Kept (item x)

instance Open Bool
    type Item = Nat
    fn item x
        1

fn kept x -> r : x~Bool, r~Kept Nat
    held x

# Through another, with the class's parameter.
class Chain s
    type All = List Two
    type Two = (One, s)
    type One = Int
    fn chain x -> r : x~s, r~All

instance Chain Int
    fn chain x
        [(x, x)]

instance Chain (List a)
    type One = Option a
    fn chain x
        [(None, x)]

instance Chain Bool
    type Two = String
    fn chain x
        ["a"]

fn through x -> r : x~List Bool, r~List (Option Bool, List Bool)
    chain x

# A class of another module, whose names aren't imported.
instance Far Int
    fn far x
        []

instance Far Bool
    type Item = Nat
    fn far x
        [1]

fn far_nats x -> r : x~Bool, r~List Nat
    far x

lemma whole
    ensures part True == [1]
