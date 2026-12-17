module cycle_type_uses

# A type in a dependency cycle isn't checked: the cycle is reported once,
# and every use of the type's values is quiet.

record Box
    v~Int, small (Box v)

fn small b -> r : b~Box, r~Bool
    true

enum Shape
    Dot
    Circle r : r~Int, round (Circle r)

fn round s -> r : s~Shape, r~Bool
    true

fn field b -> r : b~Box, r~Int
    b.v

fn build -> r : r~Box
    Box 3

fn by_con b -> r : b~Box, r~Int
    match b
        Box v -> v

fn by_record b -> r : b~Box, r~Int
    match b
        Box { v } -> v

fn make -> r : r~Shape
    Shape.Circle 1

fn by_enum s -> r : s~Shape, r~Int
    match s
        Circle r -> r
