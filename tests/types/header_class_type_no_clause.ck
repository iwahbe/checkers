# A type of a class that no clause of the class gives, of its parameter and
# of its own type.
module header_class_type_no_clause

class Has s
    type Elem

class OfParam s
    fn param x -> r : x~Has.Elem s, r~s

class OfType s
    type Part
    fn part x -> r : x~Has.Elem Part, r~s
