# The path of an import with an error: its list says what it brings.
module broken_import_path

import broken_imports.. shapes (Shape, Named, area as area_of)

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

fn renamed x -> r : x~Shape, r~Int
    area_of x

fn by_its_own_name x -> r : x~Shape, r~Int
    area x

fn unknown -> r : r~Missing
    0
