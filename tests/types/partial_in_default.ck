# A class's default is checked once, in the class: its call of a `partial`
# function is E0302 there, not again at each instance that takes it.
module partial_in_default

partial fn spin n -> r : n~Int, r~Int
    spin n

class Step t
    fn step x -> r : x~t, r~t
    fn again x -> r : x~t, r~t
        let _ = spin 0
        x

instance Step Int
    fn step x
        x

instance Step Bool
    fn step x
        x
