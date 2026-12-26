module build_errors

import std.collection.set (Set)

# A set isn't built from an element and a set: its order is its own.
fn no_instance -> r : r~Set Int
    [1, 2]

fn only_matched x xs -> r : Seq s, x~Seq.Elem s, xs~s, r~s
    x :: xs

fn element -> r : r~Bytes
    [1, 300]

fn length -> r : r~(b~Bytes, len b == 4)
    [1, 2]
