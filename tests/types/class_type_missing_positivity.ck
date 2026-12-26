module class_type_missing_positivity

# Where an instance is missing or wrong, that is the only error: nothing is
# said of where its type puts the type that holds it.

class Carrier t
    type C

enum Without
    MkWithout xs : xs~List (Carrier.C Without)

enum Wrong
    MkWrong xs : xs~List (Carrier.C Wrong)

instance Carrier Wrong
    type C = Missing -> Int
