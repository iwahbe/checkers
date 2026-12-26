module universe_equations

# A type whose values only say which type another is.

record Any
    t~Type
    x~t

enum IsAny a : a~Type
    MkIsAny : a == Any

fn given i v -> r : i~IsAny a, v~Any, r~a
    match i
        MkIsAny -> v

fn taken i v -> r : i~IsAny a, v~a, r~Any
    match i
        MkIsAny -> v

fn through i v -> r : i~IsAny a, v~a, r~Any
    taken i v

# Not a loop: each `Any` is larger than the one it holds.
fn once v -> r : v~Any, r~Any
    given MkIsAny (Any Any (through MkIsAny v))

fn by_given n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_given (n - 1) (given MkIsAny (Any Any v))

fn by_taken n v -> r : n~Int, n >= 0, v~Any, r~Any
    decreasing n
    if n == 0 then v else by_taken (n - 1) (Any Any (taken MkIsAny v))
