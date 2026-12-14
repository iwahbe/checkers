module type_on_variable

# A type computed from a value that is a variable can't be computed: a
# mismatch involving it says which variable, with a label at it, and how
# to make the value known (SPEC §8.9).

fn pick b -> t : b~Bool, t~Type
    if b then Int else String

enum Shape
    Dot
    Line
    Square

fn width s -> t : s~Shape, t~Type
    match s
        Dot    -> Unit
        Line   -> Int
        Square -> (Int, Int)

# A parameter typed from another.
fn by_param b x -> r : b~Bool, x~pick b, r~Int
    x

fn by_enum s x -> r : s~Shape, x~width s, r~Int
    x

# A field typed from an earlier field.
record Tagged
    is_num~Bool
    v~pick is_num

fn by_field t -> r : t~Tagged, r~Int
    t.v

# A result typed from an argument.
fn zero b -> r : b~Bool, r~pick b
    match b
        True  -> 0
        False -> ""

fn by_result b -> r : b~Bool, r~Int
    zero b

# A `match` on the variable: each arm knows the type.
fn matched b x -> r : b~Bool, x~pick b, r~Int
    match b
        True  -> x
        False -> 0
