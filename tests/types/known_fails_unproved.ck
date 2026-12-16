module known_fails_unproved

# A known value whose computation would fail when compiling: in a program
# that relies on no `admit`, the operation's guard is an obligation, and it
# isn't proved (SPEC §8.9), so the program doesn't compile and nothing is
# computed. `tests/stage/failing_known_arg.ck` relies on an `admit`.

fn quot a b -> r : a~Nat, b~Nat, 1 <= b, r~Nat
    a / b

fn scale n x -> y : n~Nat, x~Int, y~Int
    x * n

fn by_arg x -> r : x~Int, r~Int
    scale (quot 7 0) x
