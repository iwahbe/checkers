module class_fn_dependent_result_other_module

# An instance of another module's class whose function's result's type
# mentions its parameter: the result's type is the class's, at the call's
# argument.

import class_home.boxed (Box, Make)

instance Make Int
    fn make k x
        Box x

fn made x -> r : x~Int, r~Box 2
    Make.make 2 x

lemma made_keeps_tag
    ensures (made 9).tag == 9

fn wrong x -> r : x~Int, r~Box 1
    Make.make 2 x
