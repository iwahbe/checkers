module effects

fn binds sys
    let System { fs, term = t } = sys
    do
        line <- terminal.read_line t
        ((a, b), fs) <- pair_op 1 fs
        terminal.print_line "done" t
        pure line

fn behaviours jobs screen sched
    do
        when j = jobs using sched
            pure j
        when j = jobs, s = screen using sched
            let j2 = add 1 j
            pure (j2, s)
        pure 0

# Layout is off inside brackets, so a block lambda is bound or passed with `$`.
fn block_lambda xs
    let step = \x ->
        let y = x + 1
        y * 2
    map step xs
