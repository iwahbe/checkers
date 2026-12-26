# A module with a syntax error: what it would give isn't unknown here.
module broken_import_module

import broken_imports.broken
import broken_imports.broken (Shape, area as area_of)

fn listed x -> r : x~Shape, r~Int
    match x
        Circle -> area_of 1

fn qualified x -> r : x~broken.Shape, r~Int
    broken.area 1

fn by_its_own_name -> r : r~Int
    area 1
