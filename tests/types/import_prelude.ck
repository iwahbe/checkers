# An import of a name the prelude has too means the import's declaration:
# a standard library module's, or the program's own.
module import_prelude

import std.time (Unit, Seconds)
import import_prelude.a (size, not)

lemma unit_imported
    ensures the Unit Seconds == Seconds
lemma size_imported
    ensures size == 7
lemma not_imported
    ensures not 2 == 3
