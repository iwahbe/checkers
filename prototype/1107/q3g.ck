module q3g
import std.collection.array

fn bump xs -> r : xs~Array Int, r~Array Int, len r == len xs, forall j : j~Nat, j < len xs, r[j] == xs[j]
    xs

# a function with such a promise, as a value: its promise isn't in its type
fn use f xs -> r : f~(xs~Array Int -> r~Array Int, len r == len xs), xs~Array Int, r~Array Int, len r == len xs
    f xs

fn go xs -> r : xs~Array Int, r~Array Int, len r == len xs
    use bump xs
