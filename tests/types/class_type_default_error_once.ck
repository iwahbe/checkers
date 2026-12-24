module class_type_default_error_once

import class_type_default_error_once.tagged (Tagged)

class Holder s
    type Held = List
    fn held x -> h : x~s, h~Held

record Box b
    value~b

# A wrong default is one error, however many instances take it.
instance Holder (List a)
    fn held x
        x

instance Holder (Box b)
    fn held x
        x

instance Tagged (List a)
    fn tag x
        x

instance Tagged (Box b)
    fn tag x
        x
