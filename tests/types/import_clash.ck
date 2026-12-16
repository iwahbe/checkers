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

lemma holds
    ensures x == 1
lemma holds_holds
    ensures y == 1
lemma holds_2
    ensures w == 1
lemma holds_3
    ensures z == 3
