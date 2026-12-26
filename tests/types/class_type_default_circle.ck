module class_type_default_circle

# Defaults that name each other in a circle stand for no type: one error for
# each circle, in the class.
class Loop s
    type First = List Second
    type Second = Option Third
    type Third = (First, Int)
    type Alone = List Alone
    type Outside = List First
    fn loop x -> r : x~s, r~First
    fn outside x -> r : x~s, r~Outside

instance Loop Int
    fn loop x
        []
    fn outside x
        [x]

# One an instance gives breaks no circle.
instance Loop Bool
    type Third = Int
    fn loop x
        [Some 1]
    fn outside x
        []

# By its qualified name, it would be read from the instance.
class Read s
    type Item = Int
    type Part = List (Read.Item s)
    fn read x -> r : x~s, r~Part
