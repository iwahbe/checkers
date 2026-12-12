# The prover knows the elements of an array's or bytes' slice: no lemma
# needed.
module slice_exact

import std.bytes
import std.collection.array

lemma element xs i j k : xs~Array Int, i~Nat, j~Nat, i <= j, j <= len xs, k~Nat, k < j - i
    ensures (array.slice xs i j)[k] == xs[i + k]

lemma middle pre mid post : pre~Bytes, mid~Bytes, post~Bytes
    ensures bytes.slice (pre ++ mid ++ post) (len pre) (len pre + len mid) == mid
