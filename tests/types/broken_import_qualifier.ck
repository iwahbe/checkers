# The path of an import without a list has an error: the last name written
# may be its qualifier.
module broken_import_qualifier

import broken_imports.. shapes

fn type_and_value x -> r : x~shapes.Shape, r~Int
    shapes.area x

fn constructor -> r : r~shapes.Shape
    shapes.Shape.Circle 1

instance shapes.Named Int
    fn name x
        x

fn unknown -> r : r~Int
    missing.area 1

fn unqualified -> r : r~Int
    area 1
