module reexport.circle

export record Circle
    r~Nat

export fn area c -> n : c~Circle, n~Nat, n == 3 * c.r * c.r
    3 * c.r * c.r

internal fn twice n -> m : n~Nat, m~Nat, m == n + n
    n + n

export class Shape a
    fn sides x -> n : x~a, n~Nat

instance Shape Circle
    fn sides c
        0
