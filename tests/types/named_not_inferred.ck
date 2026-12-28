# A parameter whose type can't be inferred, with a declaration's name, of a
# function defined again.
module named_not_inferred

fn x -> r : r~Int
    0

fn f y -> r : y~Int, r~Int
    y

fn f x -> r : r~Int
    0
