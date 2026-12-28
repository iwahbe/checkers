# An instance's types are named as the module refers to them.
module named_instance_types

import same_name.a (T)
import same_name.b

class C t
    fn give x -> r : x~t, r~Int

instance C T b.T
    fn give x
        0
