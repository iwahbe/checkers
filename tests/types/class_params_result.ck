module class_params_result

# A function of a class of several parameters that mentions one of them
# only in its result's type: a use finds it from the type it expects.

record Plain
    sep~String

class Pick s h
    fn pick tag -> r : tag~s, r~h

instance Pick Plain String
    fn pick p
        p.sep

instance Pick Plain Int
    fn pick p
        0

fn as_string -> r : r~String, r == ";"
    pick (Plain ";")

fn as_int -> r : r~Int, r == 0
    pick (Plain ";")
