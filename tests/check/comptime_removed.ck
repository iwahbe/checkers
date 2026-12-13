module comptime_removed

# `comptime` is not a keyword: a value known when compiling is computed
# then without it (§8.9). Where it was written, it is an error that says
# to remove it, and the rest is checked as if it weren't there.

fn power n x -> y : n~comptime Nat, x~Int, y~Int
    decreasing n
    if n == 0 then 1 else x * power (n - 1) x

record Sized
    n~comptime Nat

fn apply f -> r : f~(v~comptime Int -> Int), r~Int
    f 1

class Scale a
    fn scale n x -> y : n~comptime Nat, x~a, y~a

instance Scale Int
    fn scale n x -> y
        x * n

# A name `comptime` is a name.
fn comptime -> n : n~Nat
    3

fn use x -> y : x~Int, y~Int
    power comptime x
