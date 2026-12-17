# A test's inputs are made from their types (§17.2): each must be a type
# whose values a run can make.
module test_inputs

import std.collection.map (Map)
import std.files (Fs, File)

record Holder
    f~(Int -> Int)

record Witnessed
    n~Nat
    w~ghost Nat

enum Nest a
    Flat x   : x~a
    Deeper n : n~Nest (List a)

test function f -> ok : f~(Int -> Int), ok~Bool, ok
    f 0 == 0

test parameter xs -> ok : xs~List a, ok~Bool, ok
    len xs >= 0

test hidden m -> ok : m~Map Int Int, ok~Bool, ok
    True

test inside h -> ok : h~Holder, ok~Bool, ok
    True

test capability_inside fss -> ok : fss~List Fs, ok~Bool, ok
    True

test nested n -> ok : n~Nest Int, ok~Bool, ok
    True

test witnessed w -> ok : w~Witnessed, ok~Bool, ok
    True

test ghostly n -> ok : n~ghost Nat, ok~Bool, ok
    True
