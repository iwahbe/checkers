module type_condition_passed

record Ab n : n~Int, n > 0
    x~Int

record Two a b : a~Int, b~Int, a > 0, b > a
    x~Int

record Hold f : f~(Int -> Type)
    x~Int

fn at f -> t : f~(Int -> Type), t~Type
    f 0

fn at_positive f -> t : f~(k~Int -> Type, k > 0), t~Type
    f 1

fn at_large f -> t : f~(k~Int -> Type, k > 3), t~Type
    f 5

fn bare y -> r : y~at Ab, r~Int
    0

fn partly y -> r : y~at_large (Two 4), r~Int
    0

fn given y -> r : y~at_large (Two (-1)), r~Int
    0

fn in_a_type y -> r : y~Hold Ab, r~Int
    y.x

fn fine_bare y -> r : y~at_positive Ab, r~Int
    y.x

fn fine_partly y -> r : y~at_large (Two 3), r~Int
    y.x
