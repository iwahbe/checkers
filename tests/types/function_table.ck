module function_table

# A function in a counterexample is the lambda the prover's model gives as
# a table: one value for every argument but those given their own.

enum Colour
    Red
    Green

record Handler
    name~Int
    run~Int -> Int

lemma variable f x : f~(Int -> Int), x~Int
    ensures f x == x

lemma overridden f : f~(Int -> Int), f 1 == 1
    ensures f 2 == 2

lemma field h : h~Handler, h.run 0 == 4
    ensures h.run 1 == 4

lemma two_arguments f : f~(Int -> Int -> Int), f 0 0 == 3
    ensures f 1 2 == 3

lemma by_colour f : f~(Colour -> Int), f Red == 1
    ensures f Green == 1

# A function the model gives as a lambda, not a table: `<function>`.
lemma no_table f : f~(Int -> Int), f == (\x -> x + 1)
    ensures f 0 == 2

# A function giving `Bool`s.
lemma predicate p : p~(Int -> Bool), p 1
    ensures p 2

# Two arguments giving `True`, every other `False`.
lemma two_keys p : p~(Int -> Bool), p 1, p 2
    ensures p 3 or p 4 or p 5

# Two arguments sharing a value other than the rest's.
lemma shared f : f~(Int -> Int), f 1 == 5, f 2 == 5, f 3 == 7, f 4 == 7
    ensures f 0 == 5

# A function of a `Bool`: its test is the argument itself.
lemma by_bool f : f~(Bool -> Int), f True == 1
    ensures f False == 1
