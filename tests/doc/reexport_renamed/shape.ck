# Shapes.
module shape

# A shape; [area] measures one.
export enum Shape
    # Round, of radius `r`.
    Circle r : r~Nat
    Square w : w~Nat

export record Point
    x~Nat

# The area of `s`.
export fn area s -> n : s~Shape, n~Nat
    1
