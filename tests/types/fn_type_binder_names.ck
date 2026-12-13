module fn_type_binder_names

# A function type shown in a message names its parameter apart from the
# locals in scope, its refinement with the arguments it is given:
# `(x1~Int, x1 < x) -> Int`, never `(x1~Int, x1 < y) -> Int`, about a `y` not in scope.

fn call f y -> r : f~(x~Int -> Int, x < y), y~Int, r~Int
    0

fn use x -> r : x~Int, r~Int
    call 5 x
