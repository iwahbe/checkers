# A negative argument names the local, not the one it hides.
module named_negative

fn size -> r : r~Int
    0

fn f x -> r : x~Int, r~Int
    x -size

fn g n -> r : n~Int, r~(Int -> Int)
    \x -> x -n
