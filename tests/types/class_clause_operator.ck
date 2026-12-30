module class_clause_operator

# An operator and a pattern find their classes through a clause on another
# class's parameter, as a call of the class's function does.

class Number a : Add a
    fn zero -> x : x~a

class Pieces s : Seq s
    fn none -> r : r~s

fn twice x -> y : Number a, x~a, y~a
    x + x

fn is_empty xs -> r : Pieces s, xs~s, r~Bool
    match xs
        []     -> True
        _ :: _ -> False
