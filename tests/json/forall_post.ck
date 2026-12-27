module forall_post

# A `forall` a function promises: its names, and the function's hover text.
fn above n -> f : n~Int, f~(Int -> Bool), forall x : x~Int, f x == (x > n)
    \x -> x > n

lemma of_two
    ensures forall n : n~Int, above n (n + 1)
