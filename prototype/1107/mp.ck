module mp
import std.collection.map
import std.collection.map (Map)
import std.collection.set
import std.collection.set (Set)
import std.collection.array

lemma chain m : m~Map Int Int
    ensures map.lookup 3 (map.insert 1 10 (map.insert 2 20 (map.insert 3 30 m))) == Some 30
    proof
        auto

lemma gone m : m~Map Int Int
    ensures map.lookup 1 (map.insert 2 5 (map.remove 1 m)) == None
    proof
        auto

lemma member s : s~Set Int
    ensures set.member 4 (set.remove 3 (set.insert 4 s))
    proof
        auto

lemma slices xs : xs~Array Int, 9 < len xs
    ensures (array.slice (array.slice xs 2 9) 1 5)[2] == xs[5]
    proof
        auto

lemma built x : x~Int
    ensures (array.reverse (array.init 5 (\i -> i * x)))[1] == 3 * x
    proof
        auto
