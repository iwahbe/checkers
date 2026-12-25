# What a function or a constructor needs is needed however it is named,
# where it is passed as a value too.
module named_either_way_errors

import named_either_way.shapes
import named_either_way.shapes (Positive, Sign, half)

fn call f -> r : f~(Int -> a), r~a
    f 0

fn function -> r : r~Int
    call half

fn function_qualified -> r : r~Int
    call shapes.half

fn record_constructor -> r : r~Positive
    call Positive

fn record_constructor_qualified -> r : r~Positive
    call shapes.Positive

fn constructor -> r : r~Sign
    call Sign.Plus

fn constructor_qualified -> r : r~Sign
    call shapes.Sign.Plus

fn module_constructor_qualified -> r : r~Sign
    call shapes.Plus

fn by_let -> r : r~Int
    let f = shapes.half
    f 0
