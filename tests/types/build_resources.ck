module build_resources

# A sequence of resources is built as a list of them is: `cons` uses its
# element and the rest exactly once.

import std.files (File)

fn array x y -> r : x~File, y~File, r~Array File
    [x, y]

fn generic x xs -> r : Build s, x~own Seq.Elem s, xs~own s, r~s
    x :: xs

fn used_after x xs -> r : x~File, xs~Array File, r~(Array File, Nat)
    let ys = x :: xs
    (ys, len xs)
