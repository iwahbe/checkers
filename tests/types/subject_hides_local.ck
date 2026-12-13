module subject_hides_local

# A refinement's subject named as a local in scope where it is shown is
# named apart from it, as a function's parameter is: `(x1~Int, x1 < 9)`.

fn small n -> r : n~Int, n < 5, r~Int
    n

fn below f -> r : f~(x~Int -> Int, x < 9), r~Int
    0

fn use x -> r : x~Int, r~Int
    below small
