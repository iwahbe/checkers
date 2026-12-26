module mh
import std.collection.map
import std.collection.map (Map)
import std.collection.set
import std.collection.set (Set)
import std.collection.array

lemma chain m : m~Map Int Int
    ensures map.lookup 3 (map.insert 1 10 (map.insert 2 20 (map.insert 3 30 m))) == Some 30
    proof
        have map.lookup_insert 3 1 10 (map.insert 2 20 (map.insert 3 30 m))
        have map.lookup_insert 3 2 20 (map.insert 3 30 m)
        have map.lookup_insert 3 3 30 m

lemma gone m : m~Map Int Int
    ensures map.lookup 1 (map.insert 2 5 (map.remove 1 m)) == None
    proof
        have map.lookup_insert 1 2 5 (map.remove 1 m)
        have map.lookup_remove 1 1 m

lemma member s : s~Set Int
    ensures set.member 4 (set.remove 3 (set.insert 4 s))
    proof
        have set.member_remove 4 3 (set.insert 4 s)
        have set.member_insert 4 4 s

lemma slices xs : xs~Array Int, 9 < len xs
    ensures (array.slice (array.slice xs 2 9) 1 5)[2] == xs[5]
    proof
        have array.slice_at (array.slice xs 2 9) 1 5 2
        have array.slice_at xs 2 9 3

lemma built x : x~Int
    ensures (array.reverse (array.init 5 (\i -> i * x)))[1] == 3 * x
    proof
        have array.reverse_at (array.init 5 (\i -> i * x)) 1
        have array.init_at 5 (\i -> i * x) 3
