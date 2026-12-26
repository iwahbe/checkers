# A name a module declares but doesn't export: the error says so, imported
# by name, qualified, or a constructor alone (E0221, E0206, E0204). The module is
# in this package, so the help says what to change there: for a constructor
# of an abstract type, dropping `abstract`; for a constructor of a type that
# isn't exported, marking the type `internal`.
module private_name

import private.shapes (area, perimeter, Size)
import private.shapes as s

lemma private_area_import
    ensures area 2 3 == 6
lemma private_perimeter_import
    ensures perimeter 2 3 == 10
lemma private_perimeter_qualified
    ensures s.perimeter 2 3 == 10

fn corner -> c : c~s.Corner
    s.Corner 0 0

fn measured -> z : z~Size
    Measured 3

fn measured_qualified -> z : z~Size
    s.Measured 3

lemma private_square_qualified
    ensures s.Square 2 == s.Square 2
