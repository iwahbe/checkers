# A diagnostic names an imported declaration as the module does: by the
# name its list gives it, a constructor through its type.
module import_lists_renamed

import import_lists_renamed.shapes (Shape as Figure, Point as Spot, Named as Labelled, area as area_of)

fn a_type -> r : r~Figure
    1

fn a_record -> r : r~Figure
    Spot 1

fn a_constructor -> r : r~Spot
    Figure.Circle 1

fn a_missing_pattern x -> r : x~Option Figure, r~Nat
    match x
        None -> 1

fn a_missing_instance x -> r : x~Figure, r~Nat
    Labelled.name x

fn a_precondition s -> r : s~Figure, r~Nat
    area_of s 0
