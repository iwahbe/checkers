module type_eq_opaque

# A case is left out only where the value's type is known to differ from
# the type its constructor builds. A sealed definition isn't known to be
# any type or value in particular, so a case it might allow must be covered.

import opaque_index.defs (secret, five, Wrap, Expr, Lit, Fixed, Other)

fn by_call e -> n : e~Expr secret, n~Int
    match e
        Other -> 0

fn by_call_covered e -> n : e~Expr secret, n~Int
    match e
        Lit _ -> 1
        _     -> 0

fn in_index e -> n : e~Expr (Wrap five), n~Int
    match e
        Other -> 0

fn in_list e -> n : e~Expr (List secret), n~Int
    match e
        Other -> 0

fn with_param e -> n : e~Expr (List a), n~Int
    match e
        Other -> 0

fn both t -> r : t~ghost Type, t == secret, t == Int, r~Nat
    0
