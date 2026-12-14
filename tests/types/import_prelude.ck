# An import of a name the prelude has too means the import's declaration:
# a standard library module's, or the program's own.
module import_prelude

import std.time (Unit)
import import_prelude.a (size, not)

check the Unit Seconds == Seconds
check size == 7
check not 2 == 3
