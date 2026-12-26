module universe_types_held

# What types that hold types are for: values of different types in a list,
# a typed expression, a list of values that hold types given to a generic
# function.

record Shown
    t~Type
    x~t
    show~(t -> String)

fn show_all xs -> r : xs~List Shown, r~List String
    match xs
        []        -> []
        s :: rest -> s.show s.x :: show_all rest

fn mixed -> r : r~List Shown
    [Shown Int 1 (\n -> "int"), Shown String "a" (\s -> s)]

fn size_of xs -> r : xs~List a, r~Int
    match xs
        []        -> 0
        x :: rest -> 1 + size_of rest

fn mixed_size -> r : r~Int
    size_of mixed

enum Expr t : t~Type
    Num n    : n~Int, t == Int
    App f x  : f~Expr (a -> t), x~Expr a
    Pair a b : a~Expr u, b~Expr v, t == (u, v)

fn eval e -> r : e~Expr t, r~t
    match e
        Num n    -> n
        App f x  -> (eval f) (eval x)
        Pair a b -> (eval a, eval b)

# One in another, as deep as is written.
record Any
    t~Type
    x~t

fn nested v -> r : v~Any, r~Any
    Any Any (Any (List Any) [v, Any Int 3])

fn unnested e -> r : e~Expr (Expr a), r~a
    eval (eval e)

# A polymorphic function given its own type.
type Same = f~(a~Type -> (a -> a))

fn same_twice f -> r : f~Same, r~Same
    f Same f

# A list of types.
fn listed -> r : r~Int
    len [Int, Bool]
