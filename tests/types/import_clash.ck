# Two imports that bring in one name for different declarations: an error
# at the second, whichever kinds of import they are, and the name means
# the first's; a constructor listed is a name like any other. A module's own
# declaration hides an import of its name.
module import_clash

import import_clash.a (x, y, z, Circle)
export import import_clash.a (w)
import import_clash.b (x)
export import import_clash.b (y)
import import_clash.b (w, Circle)

fn z -> n : n~Nat
    3

lemma x_means_first_import
    ensures x == 1
lemma y_means_first_import
    ensures y == 1
lemma w_means_first_import
    ensures w == 1
lemma own_z_hides_import
    ensures z == 3
