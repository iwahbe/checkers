module oneshot_parts

# The branches of an `if` whose type is inferred share `own` wherever one of
# them has it, at any depth: a tuple's part, a list's element, the first
# element of `x :: xs`. No branch's part decides a later one's.

import std.io (Io)

fn in_tuple k c -> r : k~own (Nat -> Io Unit), c~Bool, r~Io Unit
    let (j, kept) = if c then (skip, Some k) else (\a -> k a, None)
    do
        j 1
        use kept

fn in_tuple_twice k c -> r : k~own (Nat -> Io Unit), c~Bool, r~Io Unit
    let (j, kept) = if c then (skip, Some k) else (\a -> k a, None)
    do
        j 1
        j 2
        use kept

fn in_list k c -> r : k~own (Nat -> Io Unit), c~Bool, r~Io Unit
    let (js, kept) = if c then ([skip], Some k) else ([\a -> k a], None)
    do
        run_all js
        use kept

fn in_cons k c -> r : k~own (Nat -> Io Unit), c~Bool, r~Io Unit
    let (js, kept) = if c then ([skip], Some k) else ((\a -> k a) :: [], None)
    do
        run_all js
        use kept

fn in_cons_twice k c -> r : k~own (Nat -> Io Unit), c~Bool, r~Io Unit
    let (js, kept) = if c then ([skip], Some k) else ((\a -> k a) :: [], None)
    do
        run_all js
        run_all js
        use kept

fn use o -> r : o~Option (own (Nat -> Io Unit)), r~Io Unit
    match o
        Some k -> k 2
        None   -> pure ()

fn run_all js -> r : js~List (own (Nat -> Io Unit)), r~Io Unit
    match js
        []        -> pure ()
        j :: rest ->
            do
                j 0
                run_all rest

fn skip a -> r : a~Nat, r~Io Unit
    pure ()
