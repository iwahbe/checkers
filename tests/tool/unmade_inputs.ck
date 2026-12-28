# A test none of whose inputs can be made fails: a value of `Deep` has more
# parts than any case's size gives it.
module unmade_inputs

type Large = n~Nat, n >= 5000

fn numbers n -> r : n~Nat, r~Type
    if n == 0 then () else (Int, numbers (n - 1))

record Deep
    n~Large
    xs~numbers n

test deep d -> ok : d~Deep, ok~Bool, ok
    d.n >= 0
