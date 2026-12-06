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
