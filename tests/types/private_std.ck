# A name a standard-library module declares but doesn't export: the error
# says it is private and suggests no change to the standard library
# (E0204, E0206, E0221).
module private_std

import std.collection.list (reverse_onto)
import std.collection.list

lemma reverse_onto_imported
    ensures reverse_onto [1] [] == [1]
lemma reverse_onto_qualified
    ensures list.reverse_onto [1] [] == [1]
