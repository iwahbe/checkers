module overlap_elsewhere.shapes

export class Fill f a
    fn fill x y -> r : x~f, y~a, r~Int

export record Page
    n~Int

instance Fill Page a
    fn fill p y
        p.n
