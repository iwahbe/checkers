module type_eq_in_type_nested_wanted

# A type's equation assumed from a parameter's type at any depth is wanted
# at each call: an empty list holds no `Same a b` that was checked.

record Same a b : a == b
    tag~Int

fn cast ps x -> r : ps~List (Same a b), x~a, r~b
    x

fn by_list s -> n : s~String, n~Int
    cast [] s

fn by_option s -> n : s~String, n~Int
    cast_some None s

fn cast_some p x -> r : p~Option (Same a b), x~a, r~b
    x

fn same x -> r : x~Int, r~Int
    cast [] x
