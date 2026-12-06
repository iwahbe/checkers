module refined_arg_pattern_many

# Many queries whose facts are about a call given a function of a refined
# parameter type, proved at once.

import refined_arg_pattern.lib (Box, wrap)

lemma above1 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 1
    ensures (wrap f).get k > 1

lemma above2 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 2
    ensures (wrap f).get k > 2

lemma above3 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 3
    ensures (wrap f).get k > 3

lemma above4 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 4
    ensures (wrap f).get k > 4

lemma above5 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 5
    ensures (wrap f).get k > 5

lemma above6 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 6
    ensures (wrap f).get k > 6

lemma above7 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 7
    ensures (wrap f).get k > 7

lemma above8 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 8
    ensures (wrap f).get k > 8

lemma above9 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 9
    ensures (wrap f).get k > 9

lemma above10 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 10
    ensures (wrap f).get k > 10

lemma above11 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 11
    ensures (wrap f).get k > 11

lemma above12 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 12
    ensures (wrap f).get k > 12

lemma above13 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 13
    ensures (wrap f).get k > 13

lemma above14 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 14
    ensures (wrap f).get k > 14

lemma above15 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 15
    ensures (wrap f).get k > 15

lemma above16 f k : f~(Nat -> Nat), k~Int, (wrap f).get k > 16
    ensures (wrap f).get k > 16
