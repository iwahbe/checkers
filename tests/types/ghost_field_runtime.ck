module ghost_field_runtime

record R
    n~Nat
    g~ghost Nat

record Box a
    v~Nat
    t~ghost a

fn keep x -> m : x~Nat, m~Nat
    x

fn erased x -> m : x~ghost Nat, m~Nat
    0

# Read at run time: each is an error.
fn by_field r -> m : r~R, m~Nat
    r.g

fn by_match r -> m : r~R, m~Nat
    match r
        R _ k -> k

fn by_guard r -> m : r~R, m~Nat
    match r
        R n g if g > 0 -> n
        R n _ -> n

fn by_closure r -> f : r~R, f~(Nat -> Nat)
    \x -> x + r.g

fn by_let r -> m : r~R, m~Nat
    let R { g } = r
    g

fn by_nested r -> m : r~R, m~Nat
    match r
        R _ 0 -> 0
        R _ _ -> 1

fn by_param b -> x : b~Box a, x~a
    b.t

# Erased: none is a use at run time.
fn by_ghost_arg r -> m : r~R, m~Nat
    erased r.g

fn by_ghost_field r -> s : r~R, s~R
    R (keep r.n) r.g

fn by_pattern_ghost r -> m : r~R, m~Nat
    match r
        R n g -> erased g

fn by_constraint r -> m : r~R, r.g > 0, m~Nat
    r.n
