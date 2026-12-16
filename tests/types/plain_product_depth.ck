module plain_product_depth

# A plain product says nothing of its own, so the prover looks through it
# without counting it as a datatype: a tuple's fourth part, three pairs
# deep, keeps its refinement, and so does a plain record's.

record Two a b
    x~a
    y~b

type Big = n~Int, n > 3

fn fourth t -> r : t~(Int, Int, Int, Big), r~Int, r > 3
    t.second.second.second

fn deepest t -> r : t~Two Int (Two Int (Two Int Big)), r~Int, r > 3
    t.y.y.y
