module oneshot_declared_type

# A function to call exactly once (`own (Unit -> Int)`) given where a type
# parameter is expected (`Some`'s field `x~a`, `wrap`'s `x~own a`), a tuple's
# item or a list's element, or as a lambda's result: what decided that
# type (a declared result, a parameter's or a field's type) is to blame,
# not the field or parameter, which takes any type. The error is reported
# at what holds the function, whose type has `own` there; a branch of an
# `if` is where the `if` is.

record Pair a b
    fst~a
    snd~b

record Box
    v~Option (Unit -> Int)

fn by_result k -> r : k~own (Unit -> Int), r~Option (Unit -> Int)
    Some k

fn by_two_params k -> r : k~own (Unit -> Int), r~Pair (Unit -> Int) Int
    Pair k 1

fn by_param k -> r : k~own (Unit -> Int), r~Int
    take (Some k)

fn by_branch c k -> r : c~Bool, k~own (Unit -> Int), r~Int
    take (if c then Some k else None)

fn by_field k -> r : k~own (Unit -> Int), r~Box
    Box (Some k)

fn nested k -> r : k~own (Unit -> Int), r~Option (Option (Unit -> Int))
    Some (Some k)

fn by_function k -> r : k~own (Unit -> Int), r~Option (Unit -> Int)
    wrap k

fn by_tuple k -> r : k~own (Unit -> Int), r~(Unit -> Int, Int)
    (k, 1)

fn by_list k -> r : k~own (Unit -> Int), r~List (Unit -> Int)
    [k]

fn by_cons k -> r : k~own (Unit -> Int), r~List (Unit -> Int)
    k :: []

fn by_lambda k -> r : k~own (Unit -> Int), r~(Unit -> Option (Unit -> Int))
    \_ -> Some k

# Declared with `own` where it is needed: no error.
fn declared k -> r : k~own (Unit -> Int), r~Option (own (Unit -> Int))
    Some k

fn take o -> r : o~Option (Unit -> Int), r~Int
    match o
        Some f -> f ()
        None   -> 0

fn wrap x -> r : x~own a, r~Option a
    Some x
