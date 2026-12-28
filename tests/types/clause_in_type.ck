module clause_in_type

import clause_in_type_lib (Kind, kind_of)

# A type that waits for a clause's instance (`Kind s`) depends on no
# variable of the program's: the message names none.

fn takes x -> r : x~Int, r~Bool
    True

fn wrong s f -> r : Kind s, s~ghost Type, f~(Int -> kind_of s), r~Bool
    takes (f 1)
