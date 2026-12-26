module nested_through

enum Left a
    L0
    L1 head right : head~a, right~Right (a, a)

enum Right a
    R0
    R1 head lefts : head~a, lefts~List (Left a)

fn mutual l -> r : l~Left Nat, r~Bool, r
    match l
        L1 x (R1 (y, _) (Cons (L1 (z, _) _) _)) -> x >= 0 and y >= 0 and z >= 0
        _                                       -> True

enum Twice f a : f~(Type -> Type), a~Type
    Both x : x~f (f a)

enum Made f a : f~(Type -> Type), a~Type
    M0
    M1 head next : head~f a, next~Made (Twice f) a

fn remade m -> r : m~Made List Nat, r~Bool, r
    match m
        M1 (Cons x _) (M1 (Both (Cons (Cons y _) _)) _) -> x >= 0 and y >= 0
        _                                               -> True
