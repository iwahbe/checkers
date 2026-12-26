module positivity_witness

# Types that say which type another is, accepted where what a `match` can
# learn puts no type to the left of an `->` in its own constructors.

# A value of any type with a witness, the type itself among them.
enum Rep t : t~Type
    IsNat      : t == Nat
    IsDyn      : t == Dyn
    IsList r   : r~Rep a, t == List a
    IsPair a b : a~Rep u, b~Rep v, t == (u, v)

record Dyn
    rep~Rep t
    x~t

# A witness holds no value of the type it says `t` is, so a function may take
# it, or a type that takes one, where `t` itself may not be.
enum Shown
    MkShown x show : x~Dyn, show~(Rep t -> t -> String)
    Many all       : all~List Shown

record Takes a
    f~(a -> String)

enum RepT t : t~Type
    IsT : t == T

enum T
    MkT rep x show by : rep~RepT t, x~t, show~(RepT t -> String), by~Takes (RepT t)

# Functions among them, where none takes the type.
enum Code t : t~Type
    CNat     : t == Nat
    CFun a b : a~Code u, b~Code v, t == (u -> v)

record Value
    code~Code t
    x~t

# Expressions indexed by their type, functions and quoted ones too.
enum Expr t : t~Type
    Lit n     : n~Nat, t == Nat
    Truth b   : b~Bool, t == Bool
    Both x y  : x~Expr u, y~Expr v, t == (u, v)
    First x   : x~Expr (t, v)
    Lam u v f : u~Type, v~Type, f~Expr v, t == (u -> v)
    App f x   : f~Expr (u -> t), x~Expr u
    Quote e   : e~Expr u, t == Expr u

# A function field of a type no equation says anything of.
enum Object
    MkObject state step : state~t, step~(t -> t)
    Group all           : all~List Object
