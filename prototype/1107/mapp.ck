module mapp
import std.collection.array

fn each f xs -> r : f~(Int -> Int), xs~Array Int, r~Array Int, len r == len xs, forall k : k~Nat, k < len xs, r[k] == f xs[k]
    have mapped f xs
    array.map f xs

lemma mapped f xs : f~(Int -> Int), xs~Array Int
    ensures forall k : k~Nat, k < len xs, (array.map f xs)[k] == f xs[k]
    proof
        have array.map_at f xs k

lemma uses xs : xs~Array Int, 3 < len xs
    ensures (each (\x -> x + 1) xs)[3] == xs[3] + 1
    proof
        auto

lemma twice xs : xs~Array Int, 3 < len xs
    ensures each (\x -> x + 1) (each (\x -> x * 2) xs) == each (\x -> 2 * x + 1) xs
    proof
        auto
