module import_lists_errors.shapes

export enum Shape
    Circle r : r~Nat
    Square w : w~Nat

export abstract enum Hidden
    One

export type Drawing = s~Shape

export record Point
    x~Nat

export class Named a
    fn name x -> n : x~a, n~Nat

export fn area s -> n : s~Shape, n~Nat
    1
