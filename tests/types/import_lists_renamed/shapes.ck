module import_lists_renamed.shapes

export enum Shape
    Circle r : r~Nat

export record Point
    x~Nat

export class Named a
    fn name x -> n : x~a, n~Nat

export fn area s n -> r : s~Shape, n~Nat, n > 0, r~Nat
    n
