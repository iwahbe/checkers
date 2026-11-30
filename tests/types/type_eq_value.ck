module type_eq_value

# A function used as a value before the argument its type equation is about
# is given keeps the equation in its type: each call of the value is asked
# it, and so is a function type it is passed as.

fn zero t -> r : t~ghost Type, t == Int, r~t
    0

fn same a b -> r : a~ghost Type, b~ghost Type, a == b, r~Int
    0

enum Same a b : a~Type, b~Type, a == b
    Refl

fn first t ps -> r : t~ghost Type, ps~List (Same t Int), r~Int
    0

enum Hidden
    Hide t x : t~ghost Type, x~t, t == Int

fn by_con -> h : h~Hidden
    let k = Hide
    k Bool True

fn by_con_good -> h : h~Hidden
    let k = Hide
    k Int 1

fn by_let -> r : r~Bool
    let g = zero
    g Bool

fn by_let_good -> r : r~Int
    let g = zero
    g Int

fn by_partly -> r : r~Int
    let h = same Int
    h Bool

fn by_partly_good -> r : r~Int
    let h = same Int
    h Int

fn by_param_type -> r : r~Int
    let f = first
    f Bool []

fn by_param_type_good -> r : r~Int
    let f = first
    f Int []

# Written in a function type: assumed in its body, wanted at its calls.
fn zero_of t -> r : t~Type, t == Int, r~t
    0

fn twice f -> r : f~(t~Type -> r~t, t == Int), r~Int
    f Int + f Int

fn twice_wrong f -> r : f~(t~Type -> r~t, t == Int), r~Bool
    f Bool

fn by_arg -> r : r~Int
    twice zero_of

fn by_lambda -> r : r~Int
    twice (\t -> 1)

# Where any type may be passed, the equation can't be met.
fn any f -> r : f~(t~Type -> Int), r~Int
    f Bool

fn same_of a b -> r : a~Type, b~Type, a == b, r~Int
    0

fn by_any -> r : r~Int
    any (same_of Int)

fn by_any_good -> r : r~Int
    twice (\t -> any (\u -> 2))

# A function type's equation is about its parameter, never its result.
fn promised f -> r : f~(t~Type -> r~Type, r == Int), r~Int
    0
