module value_signature_late

# What a use's conditions call is found once every unknown in them is
# solved: `via`'s `n` and `m` are fixed by the argument after it.
enum Peano
    Zero
    Succ p : p~Peano

record Tag n m : n~Peano, m~Peano
    x~Int

fn apply f t -> r : f~(Tag n m -> Int), t~Tag n m, r~Int
    f t

fn same n m -> r : n~Peano, m~Peano, r~Int
    apply via_same (the (Tag n m) (Tag 1))

fn via_same t -> r : t~Tag n m, r~Int, same n m == same n m
    t.x

# Smaller as a structure, with no measure to guess.
fn swap n m -> r : n~Peano, m~Peano, r~Int
    match n
        Zero   -> 0
        Succ p -> apply via_swap (the (Tag m p) (Tag 1))

fn via_swap t -> r : t~Tag n m, r~Int, swap n m == swap n m
    t.x
