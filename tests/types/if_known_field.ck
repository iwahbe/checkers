module if_known_field

# A field as the condition: in each branch it is `True` or `False` for
# computing the types of the fields computed from it.

fn pick b -> t : b~Bool, t~Type
    if b then Int else String

record Tagged
    is_num~Bool
    v~pick is_num

fn num t -> r : t~Tagged, r~Int
    if t.is_num then t.v else 0

fn text t -> r : t~Tagged, r~String
    if t.is_num then "" else t.v

# The same as a `match` on the field.
fn by_match t -> r : t~Tagged, r~Int
    match t.is_num
        True  -> t.v + 1
        False -> 0
