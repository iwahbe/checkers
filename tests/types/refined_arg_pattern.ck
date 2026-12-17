module refined_arg_pattern

# A function field of a call's result is a member of its type at each of its
# applications, where the call is given a function of a refined parameter
# type: a goal that is its own premise is proved.

import refined_arg_pattern.lib (Box, wrap)

lemma by_premise f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 0
    ensures (wrap f).get k > 0
