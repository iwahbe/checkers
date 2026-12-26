module class_type_default_at_defaults.lib

export class Limit a
    fn limit a -> n : a~ghost Type, n~Nat

instance Limit Int
    fn limit a
        0

instance Limit Bool
    fn limit a
        5

export class Kept s
    type Item = Int : Limit Item
    type Part = Nat : n~Nat, n >= limit Item
    fn kept x -> r : x~s, r~Part
