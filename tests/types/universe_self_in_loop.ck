module universe_self_in_loop

# A type that holds a type can't hold itself: a loop that puts its value in
# another each time around would need one that does.

record Any
    t~Type
    x~t

fn by_record n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_record (n - 1) (Any Any v)

# Through an equation.
enum Alike a : a~Type
    MkAlike b : b~Type, a == b

fn other s -> t : s~Alike a, t~Type
    match s
        MkAlike b -> b

fn by_equation n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_equation (n - 1) (Any (other (MkAlike Any)) v)

# Through a class's type.
class Named a
    type Mine
    fn mine x -> r : x~a, r~Mine

instance Named Any
    type Mine = Any
    fn mine x
        x

fn by_class n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_class (n - 1) (Any Any (mine v))

# Through a function given a type.
fn same x -> r : x~a, r~a
    x

fn by_argument n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_argument (n - 1) (Any (same Any) v)

# Through what exists only when checking.
record Erased
    t~ghost Type
    x~ghost t

fn by_ghost n v -> r : n~Int, n >= 0, v~Erased, r~Erased
    decreasing n
    if n == 0 then v else by_ghost (n - 1) (Erased Erased v)
