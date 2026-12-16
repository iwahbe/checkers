# An import of a name the prelude has too means the import's declaration:
# a standard library module's, or the program's own.
module import_prelude

import std.time (Unit)
import import_prelude.a (size, not)

lemma the_unit_seconds
    ensures the Unit Seconds == Seconds
lemma size_holds
    ensures size == 7
lemma holds
    ensures not 2 == 3
