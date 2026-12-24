module broken_import.shapes

export enum Shape
    Circle
    Square

export fn listed_after x -> r : x~Shape, r~Int
    0
