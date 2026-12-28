# A test is checked as a `partial fn` is (§17.1): its calls' preconditions
# are proved under its own, it may call `partial` code, and what only a test
# uses isn't unused. Tests are named apart from everything else.
module test_checked

partial fn forever n -> r : n~Int, r~Int
    forever (n + 1)

fn only_tested x -> y : x~Int, y~Int
    x + 1

test in_bounds xs i -> ok : xs~Array Int, i~Nat, i < len xs, ok~Bool, ok
    xs[i] == xs[i]

test out_of_bounds xs i -> ok : xs~Array Int, i~Nat, ok~Bool, ok
    xs[i] == xs[i]

test calls_partial x -> ok : x~Int, ok~Bool, ok
    forever x == 0

test uses x -> ok : x~Int, ok~Bool, ok
    only_tested x > x

test uses x -> ok : x~Int, ok~Bool, ok
    True

fn uses x -> y : x~Int, y~Int
    x

test forall_pre xs -> ok : xs~Array Int, all_positive: forall i : i~Nat, i < len xs implies xs[i] > 0, ok~Bool, ok
    True
