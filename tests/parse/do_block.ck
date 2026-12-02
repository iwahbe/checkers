module do_block

# A `do` block's lines: binds, lines whose result is thrown away, `let`s,
# and its value last.

fn lines a b
    do
        x <- a
        (p, q) <- b x
        a
        let y = x + p
        z <-
            let w = y * 2
            b w
        pure (y, z)
