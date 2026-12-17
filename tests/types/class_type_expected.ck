module class_type_expected

# A call checked against a type naming a class's type: the class's type
# doesn't tell which type it is at, so the call's type parameter is found
# from its argument, and only then compared with the type expected.

class Has c
    type Item

fn none x -> r : Has u, x~u, r~List (Has.Item u)
    []

# `Has.Item t` is `Has.Item s` by the equation.
fn by_equation y -> r : Has s, Has t, Has.Item t == Has.Item s, y~t, r~List (Has.Item s)
    none y

# Without it, they differ.
fn differ y -> r : Has s, Has t, y~t, r~List (Has.Item s)
    none y
