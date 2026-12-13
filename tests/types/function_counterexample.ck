module function_counterexample

import std.collection.array

# A function in a counterexample is shown as a lambda wherever it is: a
# variable, a field, a constructor's argument, a list, an option, a tuple,
# an array.

record Handler
    name~Int
    run~Nat -> Int

enum Choice
    Plain n : n~Int
    Call f  : f~(Int -> Bool)

lemma field h : h~Handler
    ensures h != Handler h.name h.run

lemma argument c g : c~Choice, g~(Int -> Bool)
    ensures c != Call g

lemma variable f x : f~(Int -> Int), x~Int
    ensures f x == x

lemma curried f : f~(Int -> Int -> Int)
    ensures f 1 2 == 3

lemma in_list fs : fs~List (Int -> Int)
    ensures fs == []

lemma in_option o : o~Option (Int -> Int)
    ensures o == None

lemma in_tuple p n f : p~(Int, Int -> Int), n~Int, f~(Int -> Int)
    ensures p != (n, f)

lemma in_array xs : xs~Array (Int -> Int)
    ensures len xs == 0
