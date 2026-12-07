module do_line_gave

# After a `do` block's line, the rest of the block is where `bind` calls
# it: where the line gave `Ok`, `Some` or `Som`, with the value it binds.

fn positive x -> r : x~Int, r~Result String Unit
    if x > 0 then Ok () else Err "not positive"

fn by_line x -> r : x~Int, r~Result String Nat
    do
        positive x
        Ok (x - 1)

fn above x -> r : x~Int, r~Option Int
    if x > 0 then Some x else None

fn by_bind x -> r : x~Int, r~Option Nat
    do
        y <- above x
        z <- above (y - 1)
        Some (z - 1)

enum Opt a
    Non
    Som x u : x~a, u~Unit

instance Functor Opt
    fn fmap g mx
        match mx
            Non     -> Non
            Som x u -> Som (g x) u

instance Applicative Opt
    fn pure x
        Som x ()
    fn map2 g ma mb
        match ma
            Non     -> Non
            Som x _ ->
                match mb
                    Non     -> Non
                    Som y _ -> Som (g x y) ()

instance Monad Opt
    fn bind mx k
        match mx
            Non     -> Non
            Som x _ -> k x

fn som x -> r : x~Int, r~Opt Int
    if x > 0 then Som x () else Non

fn by_instance x -> r : x~Int, r~Opt Nat
    do
        y <- som x
        Som (y - 1) ()

fn too_far_by_instance x -> r : x~Int, r~Opt Nat
    do
        y <- som x
        Som (y - 2) ()

# `List`'s `bind` passes the rest on: nothing is known of what it binds.
fn by_element xs -> r : xs~List Int, r~List Nat
    do
        x <- xs
        [x - 1]

fn too_far x -> r : x~Int, r~Result String Nat
    do
        y <- above_one x
        Ok (y - 2)

fn above_one x -> r : x~Int, r~Result String Int
    if x > 0 then Ok x else Err "not positive"
