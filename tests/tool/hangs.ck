# A test that runs past its timeout.
module hangs

partial fn forever n -> r : n~Int, r~Int
    forever (n + 1)

test hangs x -> ok : x~Int, ok~Bool, ok
    forever x == x
