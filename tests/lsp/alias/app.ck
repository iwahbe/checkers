module app

import shapes (Shape as Figure, area as area_of)
import again

fn both x -> n : x~Figure, n~Nat
    area_of (Figure.Circle 1) + again.surface x
