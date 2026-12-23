# A class's function or parameter defined twice is labelled where it is
# first defined.
module named_class_twice

class C a
    fn make x -> r : x~a, r~a
    fn make x -> r : x~a, r~a

class D b b
    fn give x -> r : x~b, r~b
