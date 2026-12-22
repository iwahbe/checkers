# A name an import list gives another name: each use of the name says where
# it is given (`alias`), here or in the module it is named through; the
# declaration is what it names.
module import_alias

import import_alias.shapes (Shape as Figure, area as area_of)
import import_alias.again

fn both x -> n : x~Figure, n~Nat
    area_of (Figure.Circle 1) + again.surface x
