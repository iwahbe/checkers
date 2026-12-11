# Two imports that bring in one name for different declarations: an error
# at the second, whichever kinds of import they are, and the name means
# the first's; a constructor comes in with its type. A module's own
# declaration hides an import of its name.
module import_clash

import import_clash.a (x, y, z, Shape)
export import import_clash.a (w)
import import_clash.b (x)
export import import_clash.b (y)
import import_clash.b (w, Round)

fn z -> n : n~Nat
    3

check x == 1
check y == 1
check w == 1
check z == 3
