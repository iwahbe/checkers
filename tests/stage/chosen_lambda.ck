module chosen_lambda

# A function whose result is a lambda chosen by an `if`, called with all
# its parameters when compiling, gives the lambda's closure, shown as its
# code: `choose True` is `\x -> x + 1`.

fn choose b -> f : b~Bool, f~(Int -> Int)
    if b then \x -> x + 1 else \x -> x + 2

fn apply_all f xs -> ys : f~comptime (Int -> Int), xs~List Int, ys~List Int
    match xs
        []        -> []
        x :: rest -> f x :: apply_all f rest

fn by_choice xs -> ys : xs~List Int, ys~List Int
    apply_all (choose True) xs
