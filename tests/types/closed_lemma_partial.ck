module closed_lemma_partial

import std.collection.list

# A lemma's statement may not call `partial` code: it runs while compiling.
partial fn spin n -> r : n~Int, r~Int
    spin n

lemma partial_spin_call
    ensures spin 0 == 0

lemma partial_spin_as_argument
    ensures list.map spin [1] == [0]
