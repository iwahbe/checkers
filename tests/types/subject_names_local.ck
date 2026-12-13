module subject_names_local

# A refinement's subject shown where a local of its name is used in the
# same type is named apart from it: `(x1~Int, x1 < x)`, never
# `(x~Int, x < x)`.

fn small n -> r : n~Int, n < 5, r~Int
    n

fn call f y -> r : f~(x~Int -> Int, x < y), y~Int, r~Int
    0

fn use x -> r : x~Int, r~Int
    call small x
