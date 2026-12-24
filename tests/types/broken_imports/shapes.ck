module broken_imports.shapes

export enum Shape
    Circle r : r~Int
    Square s : s~Int

export class Named a
    fn name x -> r : x~a, r~Int

export fn area x -> r : x~Shape, r~Int
    match x
        Circle r -> r
        Square s -> s
