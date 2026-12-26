module computed_type_refined

# A type a function gives has the refinement of the type it computes to.

type Small = n~Int, n < 3

fn pick b -> t : b~Bool, t~Type
    if b then Int else Small

fn result n -> r : n~Int, r~pick False
    n                                           # error E0450

fn result_ok n -> r : n~Int, n < 3, r~pick False
    n

fn unrefined n -> r : n~Int, r~pick True
    n

fn branch b n -> r : b~Bool, n~Int, r~pick b
    if b then n else n                          # error E0450, in `else`

fn param b x -> r : b~Bool, x~pick b, r~pick b
    x

fn call n -> r : n~Int, r~Int
    param False n                               # error E0450

fn call_unrefined n -> r : n~Int, r~Int
    param True n

fn elements b xs -> r : b~Bool, xs~List (pick b), r~Int
    len xs

fn literal n -> r : n~Int, r~Int
    elements False [0, n]                       # error E0450

fn existing xs -> r : xs~List Int, r~Int
    elements False xs                           # error E0450

record Field b : b~Bool
    v~pick b

fn field n -> r : n~Int, r~Field False
    Field n                                     # error E0450
