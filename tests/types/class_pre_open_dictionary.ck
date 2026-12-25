module class_pre_open_dictionary

# A class function's precondition calls another of the class's functions,
# whose dictionary is open while the signature is elaborated, with the
# result in scope: the body, which doesn't bind the result, can still
# state the precondition as a fact, with the class's type equations given.
class Count s
    type Elem
    type Part = List s : Count Part, Count.Elem Part == Elem
    fn count xs -> n : xs~s, n~Nat
    fn cut n xs -> r : n~Nat, xs~s, n <= count xs, r~Part
        if n == 0 then [xs] else cut (n - 1) xs

instance Count (List a) : Count a
    type Elem = Count.Elem a
    fn count xs
        0
