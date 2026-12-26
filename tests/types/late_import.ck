# An import after a declaration brings its names all the same.
module late_import

fn before x -> r : x~Shape, r~Int
    area x

import broken_imports.shapes (Shape, area)
