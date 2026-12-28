module import_lists.shapes

export enum Shape
    Circle r : r~Nat
    Square w : w~Nat

export record Point
    x~Nat

export class Named a
    fn name x -> n : x~a, n~Nat

instance Named Shape
    fn name x
        7

export transparent fn area s -> n : s~Shape, n~Nat
    match s
        Circle r -> 3 * r * r
        Square w -> w * w

export let LIMIT = 10
