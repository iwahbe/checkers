module fail
import std.collection.array
import std.collection.map
import std.collection.map (Map)

lemma f1 xs j : xs~Array Int, j~Nat, 9 < len xs, j < 3
    ensures (array.slice (array.slice xs 2 9) 1 5)[j] == xs[j]
    proof
        auto

lemma f2 xs ys : xs~Array Int, ys~Array Int, 9 < len xs
    ensures array.slice (xs ++ ys) 0 9 == array.slice (ys ++ xs) 0 9
    proof
        auto

lemma f3 m j : m~Map Int Int, j~Int
    ensures map.lookup j (map.insert 1 10 (map.insert 2 20 (map.insert 3 30 m))) == map.lookup j m
    proof
        auto
