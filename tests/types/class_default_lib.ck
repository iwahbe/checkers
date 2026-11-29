module class_default_lib

# A class with defaults, for `class_default_sealed`: one sealed, one
# `transparent`.

export class Measure s
    fn size x -> n : x~s, n~Nat
    fn double x -> n : x~s, n~Nat
        2 * size x
    transparent fn triple x -> n : x~s, n~Nat
        3 * size x
