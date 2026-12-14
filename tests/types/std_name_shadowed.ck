module std_name_shadowed

# A diagnostic naming one declaration whose name means another in the
# module (here std's `Seq`, where the module declares its own) shows it as
# the module refers to it.

export enum Seq
    Empty

export fn by_list xs -> r : xs~Int, r~Int
    match xs
        [] -> 0
        _  -> 1
