# A function given as an argument is known by its type, without the `forall`s
# it promises; where the prover knows which function a value is, a call of it
# has them.
module forall_post_value

fn above n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, f x == (x > n)
    \x -> x > n

fn chosen b -> r : b~Bool, r~Bool, r
    let f = if b then above else above
    f 2 3

lemma equal f : f~(Int -> Int -> Bool), f == above
    ensures f 2 3

fn given f -> r : f~(Int -> Int -> Bool), r~Bool, r
    f 2 3

fn gives_it -> r : r~Bool
    given above
