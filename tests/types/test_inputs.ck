# A test's inputs are made from their types (§17.2): each must be a type
# whose values a run can make.
module test_inputs

import std.seq (Seq)
import std.collection.map (Map)
import std.files (Fs, File)

record Holder
    f~(Int -> Int)

record Witnessed
    n~Nat
    w~ghost Nat

# A function where `b` is `False`.
record Either
    b~Bool
    x~(if b then Int else (Int -> Int))

# A function at every argument it makes for itself.
enum Later a
    Now
    Then next f : next~Later (List a), f~(a -> Int)

enum Shown a
    ShownInt n : n~Int, a == Int

# Which instance gives `Seq.Elem s` is known only inside each value.
enum Elems s : Seq s
    Elem e     : e~Seq.Elem s
    Lists next : next~Elems (List s)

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

test in_one_arm e -> ok : e~Either, ok~Bool, ok
    True

test later l -> ok : l~Later Int, ok~Bool, ok
    True

test equation s -> ok : s~Shown Int, ok~Bool, ok
    True

test class_type e -> ok : e~Elems String, ok~Bool, ok
    True

test witnessed w -> ok : w~Witnessed, ok~Bool, ok
    True

test ghostly n -> ok : n~ghost Nat, ok~Bool, ok
    True
