module class_clause_known

# A class's type with a default and a clause on it (`Part`, `Cut Part`).
# A default checked at that default sees the clause's dictionary as the
# default type's instance; a promise through the clause holds where the
# instance is known.
class Cut s
    type Part = List s : Cut Part
    fn count xs -> n : xs~s, n~Nat
    fn cut x -> r : x~s, r~Part, Cut.count r == 1
        [x]

instance Cut (List a)
    type Part = List (List a)
    transparent fn count xs
        match xs
            []     -> 0
            _ :: _ -> 1
    fn cut x
        [x]

instance Cut Int
    transparent fn count n
        if n == 0 then 0 else 1

# Through the clause, at a known instance: the piece of an `Int`.
fn one_of n -> r : n~Int, r~List Int, Cut.count r == 1
    cut n
