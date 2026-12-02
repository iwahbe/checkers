# Every line of a `do` block is a computation of the block's monad: a line
# of another monad, or no computation, is an error naming both.
module do_monad_mismatch

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

fn digit c -> r : c~Int, r~Result String Int
    if c < 10 then Ok c else Err "big"

fn other_monad n -> r : n~Int, r~Result String Int
    do
        x <- digit n
        y <- half x
        pure y

fn not_a_computation n -> r : n~Int, r~Option Int
    do
        x <- half n
        y <- x + 1
        pure y

fn last_line n -> r : n~Int, r~Option Int
    do
        x <- half n
        digit x

# The monad comes from the first line where the type isn't written.
fn inferred n
    do
        x <- half n
        digit x

fn not_monadic n -> r : n~Int, r~Int
    do
        x <- half n
        pure x
