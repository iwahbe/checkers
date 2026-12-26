module class_type_default_meets.lib

export class Sorted s
    type Keys = List s : Ord Keys
    fn keys x -> r : x~s, r~Keys

export class Positive s
    type Count = Int : n~Int, n > 0
    fn count x -> n : x~s, n~Count

# Whether this holds depends on each instance's `value`.
export class Small s
    type Digit = Nat : d~Digit, value s d < 10
    fn value s d -> n : s~ghost Type, d~Digit, n~Nat
