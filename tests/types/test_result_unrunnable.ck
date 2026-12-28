# Refinements that a field of a test's result's type puts where no run can
# check them (§17.1): each is E0381, with the field. One that no field has,
# or that the types a value has never come to, isn't.
module test_result_unrunnable

import std.collection.map (Map)
import std.collection.map
import std.io (Io)
import std.seq (Seq)

type Small = n~Int, n < 3

record Fun a
    f~(Int -> a)

record Table a
    m~Map Int a

record Of f a : f~(Type -> Type), a~Type
    x~f a

record Hidden a
    x~ghost a

record ByHidden a
    n~ghost Nat
    x~(if n == 0 then Int else a)

# Which instance is known only when it runs.
enum Grow s : Seq s
    Stop
    Next e next : e~Seq.Elem s, next~Grow (List s)

record Holds a
    t~(Type -> Type)
    x~t a

# Its parameters written the other way round.
record Swapped b a : a~Type, b~Type
    x~a
    f~(Int -> b)

record Header s a : Seq s
    f~(Int -> Seq.Elem s)
    x~a

record Phantom a
    n~Int

record Compose f g a : f~(Type -> Type), g~(Type -> Type), a~Type
    x~f (g a)

enum Twice f b : f~(Type -> Type), b~Type
    Done y      : y~b
    More x next : x~f Int, next~Twice (Compose f List) b

test in_function n -> r : n~Int, r~Fun Small
    Fun (\x -> n)

test in_abstract -> r : r~Table Small
    Table map.empty

test applied_abstract -> r : r~Of (Map Int) Small
    Of map.empty

test applied_to_function n -> r : n~Int, r~Of List (Int -> Small)
    Of [\x -> n]

test in_ghost n -> r : n~Int, r~Hidden Small
    Hidden n

test by_ghost n -> r : n~Int, r~ByHidden Small
    ByHidden 0 n

test by_instance n -> r : n~Int, r~Grow (List Small)
    Next n Stop

test by_held n -> r : n~Int, r~Holds Small
    Holds List [n]

test of_action n -> r : n~Int, r~Io (Fun Small)
    pure (Fun (\x -> n))

test in_tuple n -> r : n~Int, r~(Small, Int, Fun Small)
    (n, 1, Fun (\x -> n))

test one_of_two n -> r : n~Int, r~Swapped Small Small
    Swapped n (\x -> n)

test class_type n -> r : n~Int, r~Header (List Small) Small
    Header (\x -> n) n

test inline n -> r : n~Int, r~Fun (k~Int, k < 3)
    Fun (\x -> n)

test no_field n -> r : n~Int, r~Phantom Small
    Phantom n

test never_applied n -> r : n~Int, r~Twice (Map Int) Small
    Done n
