module universe_functions

# Ways for a loop to put its value in a type of itself.

record Any
    t~Type
    x~t

# Two functions that call each other.
fn ping n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else pong (n - 1) (Any Any v)

fn pong n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else ping (n - 1) v

partial fn by_partial n v -> r : n~Int, v~Any, r~Any
    if n == 0 then v else by_partial (n - 1) (Any Any v)

fn by_function n k -> r : n~Int, n >= 0, k~(Any -> Any), r~Any
    decreasing n
    if n == 0 then k (Any Int 0) else by_function (n - 1) (\v -> Any Any (k v))

# Its result holds no type, but it gives the value to a function that
# takes types no larger than the first.
fn by_continuation n v k -> r : n~Int, n >= 0, v~Any, k~(Any -> Int), r~Int
    decreasing n
    if n == 0 then k v else by_continuation (n - 1) (Any Any v) k

# Through a record that holds one.
record Holder
    any~Any

fn by_holder n h -> r : n~Int, n >= 0, h~Holder, r~Holder
    decreasing n
    if n == 0 then h else by_holder (n - 1) (Holder (Any Holder h))

# A function that takes a type of functions it is one of.
type Change = f~(Any -> Any)

fn by_alias f -> r : f~Change, r~Any
    f (Any Change f)
