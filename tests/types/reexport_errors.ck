# What a re-export can't do (§6 rule 12): re-export what the module can't
# see (E0221); re-export two declarations by one name (E0299), listed or
# as everything a module exports; declare a name it re-exports (E0350);
# re-export to every importer an `internal` declaration whose interface
# names another that isn't exported (E0374).
module reexport_errors

export import reexport_errors.a (same, hidden)
export import reexport_errors.b (same)
export import reexport_errors.b
internal import reexport_errors.radii (radius, grow)
import reexport_errors.radii

export fn same -> n : n~Nat
    3

lemma same_declared_and_reexported
    ensures same == 1
