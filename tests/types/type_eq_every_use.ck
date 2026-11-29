module type_eq_every_use

# A type equation is wanted at every use, whatever the arity: a constructor
# without fields, a function without parameters, and either as a value,
# partly applied.

enum Is t : t~Type
    IsInt    : t == Int
    IsPair x : x~Int, t == Int

enum Same a b : a~Type, b~Type, a == b
    Refl

fn nothing -> r : r~List a, a == Int
    []

fn tagged x y -> r : x~a, y~Int, r~List a, a == Int
    [x]

fn apply f x -> r : f~(x~a -> b), x~a, r~b
    f x

fn by_con -> w : w~Is Bool
    IsInt

fn coerce w x -> y : w~Same a b, x~a, y~b
    x

fn by_type s -> n : s~String, n~Int
    coerce Refl s

fn by_fn -> r : r~List Bool
    nothing

fn first ps x -> r : ps~List (Same a b), x~a, r~b
    x

fn by_param_type s -> n : s~String, n~Int
    apply (first []) s

fn by_con_value -> w : w~Is Bool
    apply IsPair 1

fn by_fn_partly -> r : r~List Bool
    apply (tagged True) 1

fn good_con -> w : w~Is Int
    IsInt

fn good_type n -> m : n~Int, m~Int
    coerce Refl n

fn good_fn -> r : r~List Int
    nothing

fn good_partly -> r : r~List Int
    apply (tagged 0) 1
