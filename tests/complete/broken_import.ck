# The names read of an import whose list has an error.
module broken_import

import broken_import.shapes (Shape, 3, listed_after)

fn value x -> r : x~Shape, r~Int
    listed_‸
