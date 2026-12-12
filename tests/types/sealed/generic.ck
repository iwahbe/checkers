module sealed.generic

import std.collection.list

export fn same x -> r : x~a, r~a
    x

export fn first xs -> r : xs~List a, xs != [], r~(y~a, contains xs y)
    match xs
        x :: _ -> x

export abstract record Box +a
    item~a

export fn box x -> b : x~a, b~Box a
    Box x

export fn unbox b -> r : b~Box a, r~a
    b.item
