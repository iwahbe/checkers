module lambda_binder_names

# A function in a refinement, shown with an argument put in for a local
# of its parameter's name, has its parameter renamed: `\x1 -> v < x1 + x`,
# never `\x -> v < x + x`.

fn holds p -> r : p~(Int -> Bool), r~Bool
    p 0

fn small n -> r : n~Int, n < 5, r~Int
    n

fn call f y -> r : f~(v~Int -> Int, holds (\x -> v < x + y)), y~Int, r~Int
    0

fn use x -> r : x~Int, r~Int
    call small x
