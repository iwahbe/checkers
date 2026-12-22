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

# `Ping` comes back to itself with a longer argument, by way of `Pong`.
enum Ping a
    PingEnd x : x~a
    PingTo p  : p~Pong (List a)

record Pong a
    ping~Option (Ping a)

# Its arguments change places, and one grows.
enum Turn a b
    TurnEnd x : x~a
    Turned t  : t~Turn b (List a)

# A value argument made from its own: another each time, or the same again
# for some.
enum Count n : n~Nat
    CountEnd
    Counted c : c~Count (n + 1)

enum Parity n : n~Nat
    ParityEnd
    Halved p : p~Parity (n % 2)

# A larger argument only where `more` is `True`.
enum Grow more a : more~Bool
    Grown x next : x~a, next~(if more then Grow more (List a) else Int)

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

test inside_list ns -> ok : ns~List (Nest Int), ok~Bool, ok
    True

test mutual p -> ok : p~Ping Int, ok~Bool, ok
    True

test turning t -> ok : t~Turn Int Bool, ok~Bool, ok
    True

test counting c -> ok : c~Count 0, ok~Bool, ok
    True

test parity p -> ok : p~Parity 5, ok~Bool, ok
    True

test same_parity p -> ok : p~Parity 1, ok~Bool, ok
    True

test witnessed w -> ok : w~Witnessed, ok~Bool, ok
    True

test ghostly n -> ok : n~ghost Nat, ok~Bool, ok
    True

test ungrown g -> ok : g~Grow False Int, ok~Bool, ok
    True
