# `std.collection.map`'s lemmas, used from outside the module, where its functions are
# sealed: the value at a key after each function, counts through `Seq.len`,
# the order of `list.from`, and `ext`, by which maps with the same values at
# the same keys are equal, whatever order they were put in; and `range`,
# whose bounds must be in order.
module map_lemmas

import std.collection.list
import std.collection.map (Map, insert, remove, lookup, has)
import std.collection.map
import std.collection.set

lemma found key d m : key~k, d~v, m~Map k v
    ensures lookup key (insert key d m) == Some d
    proof
        have map.lookup_insert key key d m

lemma gone key m : key~k, m~Map k v
    ensures not (has key (remove key m))
    proof
        have map.lookup_remove key key m
        have map.has_lookup key (remove key m)

lemma grows key d m : key~k, d~v, m~Map k v, not (has key m)
    ensures Seq.len (insert key d m) == Seq.len m + 1
    proof
        have map.len_insert key d m

lemma in_order m : m~Map k v
    ensures list.sorted_by (\a b -> a < b) (list.keys (list.from m))
    proof
        have map.list_from_sorted m

lemma listed j m : j~k, m~Map k v
    ensures list.lookup j (list.from m) == lookup j m
    proof
        have map.list_from_lookup j m

lemma keys_are j m : j~k, m~Map k v
    ensures set.member j (map.keys m) == has j m
    proof
        have map.keys_member j m

# The last value given for a key wins.
lemma last_wins j a b : j~Int, a~String, b~String
    ensures lookup j (map.from [(j, a), (j, b)]) == Some b
    proof
        have map.lookup_from j [(j, a), (j, b)]

lemma left_wins j m n : j~k, m~Map k v, n~Map k v, has j m
    ensures lookup j (map.union m n) == lookup j m
    proof
        have map.lookup_union j m n
        have map.has_lookup j m

# `fmap` maps the value at each key.
lemma mapped j g m : j~k, g~(v -> w), m~Map k v, has j m
    ensures lookup j (fmap g m) != None
    proof
        have map.lookup_fmap j g m
        have map.has_lookup j m

# Two orders of insertion, at different keys, have the same values.
lemma same_values x a y b m : x~k, a~v, y~k, b~v, m~Map k v, x != y
    ensures forall j : j~k, lookup j (insert x a (insert y b m)) == lookup j (insert y b (insert x a m))
    proof
        have map.lookup_insert j x a (insert y b m)
        have map.lookup_insert j y b m
        have map.lookup_insert j y b (insert x a m)
        have map.lookup_insert j x a m

# So they are the same map.
lemma insert_commutes x a y b m : x~k, a~v, y~k, b~v, m~Map k v, x != y
    ensures insert x a (insert y b m) == insert y b (insert x a m)
    proof
        have same_values x a y b m
        have map.ext (insert x a (insert y b m)) (insert y b (insert x a m))

# Without `lookup_insert`, `lookup` of a map is sealed: nothing is known.
lemma found_unproved key d m : key~k, d~v, m~Map k v
    ensures lookup key (insert key d m) == Some d
    proof
        auto

# `range` needs its bounds in order.
fn between lo hi m -> r : lo~Int, hi~Int, m~Map Int String, r~Map Int String
    map.range lo hi m

fn ordered lo hi m -> r : lo~Int, hi~Int, m~Map Int String, r~Map Int String
    if lo <= hi then map.range lo hi m else map.empty
