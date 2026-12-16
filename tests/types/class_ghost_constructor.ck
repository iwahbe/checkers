module class_ghost_constructor

# A class's parameter applied to a type (`f a`) isn't a `Type`: a member
# can't take it as `f~ghost Type`. One error each, at the typing; nothing
# more at the member's own uses of the class, at the instance, or at a use.

class Pointed f
    fn point x -> r : x~a, r~f a
    lemma by_pin x f : x~a, f~ghost Type
        ensures point x == point x
    fn pinned v f -> r : v~f Int, f~ghost Type, r~Int

record Box a
    item~a

instance Pointed Box
    fn point x
        Box x

lemma point_boxes
    ensures point 1 == Box 1
