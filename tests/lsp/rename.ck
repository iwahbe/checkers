module rename

record Point
    x~Nat
    y~Nat

fn shift p -> r : p~Point, r~Point
    Point (p.x + 1) p.y

export fn sum a b -> n : a~Nat, b~Nat, n~Nat
    let q = shift (Point a b)
    q.x + q.y
