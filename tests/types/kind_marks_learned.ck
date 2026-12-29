module kind_marks_learned

enum IsFn f t : f~(+Type -> Type), t~Type
    Fn : t == (Under f -> Int)

# What `rep` says `t` is counts under `f`.
enum Under f : f~(+Type -> Type)
    MkUnder rep x : rep~IsFn f t, x~f t

enum IsHeld f t : f~(+Type -> Type), t~Type
    Held : t == Holder f

# `t` can be `Holder f`, which `f` only holds.
enum Holder f : f~(+Type -> Type)
    Leaf
    MkHolder is x : is~IsHeld f t, x~f t

enum IsTaken f t : f~(-Type -> Type), t~Type
    Taken : t == Taker f

# And here `f` takes it.
enum Taker f : f~(-Type -> Type)
    MkTaker is x : is~IsTaken f t, x~f t
