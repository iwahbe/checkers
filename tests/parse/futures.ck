module futures

fn f sched xs
    let (a, b, c) = par (g xs, h xs, k xs)
    let pair = map2 combine (par (one, two))
    do
        p <- future.fork sched (pure 1)
        q <- future.fork sched (pure 2)
        (x, y) <- future.join (p, q)
        r <- future.fork sched $ do
            let z = x + y
            pure z
        let s = join "," (fork_names xs)
        future.join r
