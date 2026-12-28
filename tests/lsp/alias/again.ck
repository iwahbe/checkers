module again

import shapes
export import shapes (area as surface)

export fn twice s -> n : s~shapes.Shape, n~Nat
    surface s
