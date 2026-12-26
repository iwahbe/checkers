# A list never closed, its last name not written yet.
module broken_import_unclosed

import broken_imports.shapes (Shape, Named,

fn constructors x -> r : x~Shape, r~Int
    match x
        Circle r -> r
        Square s -> s

fn constructor -> r : r~Shape
    Shape.Circle 1

instance Named Int
    fn name x
        x

fn member x -> r : x~Int, r~Int
    Named.name x

fn clause x -> r : Named a, x~a, r~Int
    Named.name x

fn unlisted x -> r : x~Shape, r~Int
    area x

fn unknown x -> r : x~Shape, r~Int
    missing x
