module effects_errors

fn no_using log sched
    do
        when l = log
            pure l
        pure 0

fn fine
    1
