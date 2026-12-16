# A name that is a constructor of the type of the value matched means that
# constructor, even where a constructor of another type by that
# name is in scope.
module constructor_from_type_first

import ctor_home.kinds (Inner, B)

enum Other
    A

fn first i -> r : i~Inner, r~Int
    match i
        A -> 0
        B -> 1

lemma first_matches_own_type
    ensures first B == 1
