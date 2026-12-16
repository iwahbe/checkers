# A set or map made from a sequence has at most as many elements as it.
module from_size

import std.collection.set
import std.collection.map

lemma set_size xs : xs~List Int
    ensures len (set.from xs) <= len xs

lemma map_size ps : ps~List (Int, Bool)
    ensures len (map.from ps) <= len ps
