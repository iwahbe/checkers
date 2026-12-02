module do_lines

# `<-` binds only in a `do` block, and a `do` block can't end with one.

fn outside a -> r : a~Option Int, r~Option Int
    x <- a
    Some x

fn ends_with_bind a -> r : a~Option Int, r~Option Int
    do
        x <- a
        y <- a

fn in_brackets xs -> r : xs~List (Option Int), r~List (Option Int)
    list.map (\x -> do
              y <- x
              pure y) xs

# `<-` is one token: this is a bind too, not `x < -1`.
fn glued x -> r : x~Int, r~Int
    x <- 1
