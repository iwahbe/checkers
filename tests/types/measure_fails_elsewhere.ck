# Each measure tried fails at some call: the one reported is the message's
# place, and a label at each other call says which measures fail there.
module measure_fails_elsewhere

fn walk x y -> r : x~Nat, y~Nat, r~Nat
    if x == 0 or y == 0
        0
    else if x > y
        walk (x - 1) (y + 1)
    else
        walk (x + 1) (y - 1)
