# A field no type has is no declaration of its name; the type's names are
# told apart.
module named_no_field

import same_name.a (T)
import same_name.b

fn size -> r : r~Int
    0

record R
    size~Int

fn of_function f -> r : f~(T -> b.T), r~Int
    f.size

record S
    n~Int

fn of_record s -> r : s~S, r~Int
    s.size

fn read_other x -> r : x~R, r~Int
    x.n

fn by_pattern r -> n : r~R, n~Int
    match r
        R { n = 1 } -> 1
        _           -> 2
