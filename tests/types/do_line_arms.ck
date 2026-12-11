module do_line_arms

# Where `bind` calls the rest of the block from two arms, the rest knows
# that the line is one of them.

enum Two a
    Stop
    A x u : x~a, u~Unit
    B u x : u~Unit, x~a

instance Functor Two
    fn fmap g mx
        match mx
            Stop  -> Stop
            A x u -> A (g x) u
            B u x -> B u (g x)

instance Applicative Two
    fn pure x
        A x ()
    fn map2 g ma mb
        match ma
            Stop  -> Stop
            A x _ -> map2_at g x mb
            B _ x -> map2_at g x mb
    # Not lawful either: `map2 g (B () x) (pure y)` is `A (g x y) ()`.
    lemma map2_pure_left g x mb
        proof
            admit
    lemma map2_pure_right g ma y
        proof
            admit

fn map2_at g x mb -> r : g~(a -> b -> c), x~a, mb~Two b, r~Two c
    match mb
        Stop  -> Stop
        A y _ -> A (g x y) ()
        B _ y -> A (g x y) ()

instance Monad Two
    fn bind mx k
        match mx
            Stop  -> Stop
            A x _ -> k x
            B _ x -> k x
    # Not a lawful monad: `bind (B () x) pure` is `A x ()`.
    lemma right_id mx
        proof
            admit

fn two x -> r : x~Int, r~Two Int
    if x > 0 then A x () else Stop

fn by_arms x -> r : x~Int, r~Two Nat
    do
        y <- two x
        A (y - 1) ()

fn too_far x -> r : x~Int, r~Two Nat
    do
        y <- two x
        A (y - 2) ()
