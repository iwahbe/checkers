module class_type_checked_against

# A value checked against a class's type that is a refined type must have
# its refinement, wherever it is checked: here a function's result, for a
# type parameter that `Seq.Elem Bytes`, a `U8`, decides.

import std.collection.list

lemma below xs : xs~Bytes
    ensures list.foldl (\acc x -> acc + x) 0 xs < 256   # error E0450
