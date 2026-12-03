module do_line_arms

# Where `bind` calls the rest of the block from two arms, the rest knows
# that the line is one of them.

enum Two a
    Stop
    A x u : x~a, u~Unit
    B u x : u~Unit, x~a

instance Monad Two
    fn pure x
        A x ()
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
