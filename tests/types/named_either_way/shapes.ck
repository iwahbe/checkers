module named_either_way.shapes

export record Point
    x~Int

export record Box a
    item~a

export record Positive
    n~Int, n > 0

export enum Sign
    Plus n : n~Int, n > 0

export class Named a
    fn name x -> r : x~a, r~Int

export fn half x -> r : x~Int, r~Int, x > 0
    x / 2
