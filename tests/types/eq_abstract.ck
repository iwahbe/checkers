module eq_abstract

import eq_abstract.defs (Tagged, Plain, tagged, plain)

# Outside its module, an abstract type compares only through an
# `instance Eq` its module declares.

fn tags x -> r : x~Int, r~Bool
    tagged x == tagged x

fn tags_of x -> r : Eq a, x~a, r~Bool
    tagged x == tagged x

fn tags_fn f -> r : f~(Int -> Int), r~Bool
    tagged f == tagged f

fn plains n -> r : n~Int, r~Bool
    plain n == plain n

fn listed xs -> r : Eq a, xs~List a, r~Bool
    xs == xs

fn plain_list ps -> r : ps~List Plain, r~Bool
    listed ps
