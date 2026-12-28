# A class's type is named as the module refers to it.
module named_class_type_holder

import named.other

enum Tree
    Node x : x~List (other.C.T Tree)

instance other.C Tree
    type T = Int
    fn give x
        0
