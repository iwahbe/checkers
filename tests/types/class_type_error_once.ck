module class_type_error_once

import class_type_error_once.holder (Holder)
import class_type_error_once.box (Box, Pair)

# A wrong type given for the class's type is one error, where it is written:
# in the functions given or taken as the default, and in the lemmas, wherever
# the class and the instance's type are declared.
instance Holder (List a)
    type Held = List
    fn held x
        x

instance Holder (Box a)
    type Held = List Missing
    fn held x
        []

# With a signature of its own, which doesn't name the class's type.
instance Holder (Pair a b)
    type Held = Box
    fn held x -> h : x~Pair a b, h~a
        x.first
