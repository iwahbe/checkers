module reexported

# A module's re-exports, as its own exports: `area` and, within the
# package, `twice`; not what it imports without re-exporting.
import reexported.shapes

fn total -> n : n~Nat
    shapes.‸
