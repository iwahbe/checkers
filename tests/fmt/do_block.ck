# do_block.ck — formatter input: a `do` block, its binds spaced and aligned as `let`s are.
module do_block

fn lines a b
    do
        x<-a
        (p,q)   <-   b x
        a
        let y = x+p
        z <-
            let w = y*2
            b w
        pure (y,z)
