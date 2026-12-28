# The result type of a function checked later.
module named_result_unknown

partial fn f x -> r : x~a, r~List a
    g 1

partial fn g x : x~Int
    let xs = f x
    2
