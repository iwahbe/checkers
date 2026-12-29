module universe_kind_marks

# A type that holds itself under a type constructor whose kind has a mark, or
# beside a type that only takes it.

record Held f : f~(+Type -> Type)
    t~Type
    x~f t

fn by_held n v -> r : n~Int, n >= 0, v~Held List, r~Held List
    decreasing n
    if n == 0 then v else by_held (n - 1) (Held (Held List) [v])

record Takes a : a~Type
    run~(a -> Int)

record Any
    t~Type
    x~t

fn by_taken n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_taken (n - 1) (Any (Takes Any, Any) (Takes (\_ -> 0), v))

# One that only takes an `Any` holds none.
fn taker n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else taker (n - 1) (Any (Takes Any) (Takes (\_ -> 0)))
