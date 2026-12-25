# An instance's type that has an error and a name given twice is one error for
# each, however often the class uses the type.
module class_type_names_twice

import class_type_error_once.holder (Holder)

instance Holder Int
    type Held = (n~Int -> n~Int, List)
    fn held x
        \n -> n

instance Holder Bool
    type Held = Missing
    type Held = Int
    fn held x
        x
