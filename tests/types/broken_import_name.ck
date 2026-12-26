# A listed name the module doesn't have is reported where it is listed.
module broken_import_name

import broken_imports.shapes (Shpae, volume as size_of)

fn listed x -> r : x~Shpae, r~Int
    size_of x

fn by_its_own_name -> r : r~Int
    volume 1
