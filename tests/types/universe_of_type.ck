module universe_of_type

# `Type` is no type a parameter may stand for.

fn held -> r : r~List Type
    []

record Box a
    x~a

fn boxed -> r : r~Box Type
    Box Int
