module literal_class_type_refined

# A number whose type is a class's type at a type decided later, by a number
# literal too, owes the refinement that type turns out to have.

import std.collection.list

type Small = n~Int, n < 3

class Limit s
    type Below

instance Limit Int
    type Below = Small

instance Limit Bool
    type Below = Int

fn limited x y -> r : Limit s, x~Limit.Below s, y~s, r~Int
    0

fn literal -> r : r~Int
    limited 5 1                                 # error E0450

fn literal_ok -> r : r~Int
    limited 2 1

fn literal_other -> r : r~Int
    limited 5 True

fn arithmetic -> r : r~Int
    limited (2 + 3) 1                           # error E0450

fn by_let -> r : r~Int
    let x = 5                                   # error E0450
    let r = limited x 1
    r

fn branch c -> r : c~Bool, r~Int
    limited (if c then 5 else 1) 1              # error E0450

fn each xs y -> r : Limit s, xs~List (Limit.Below s), y~s, r~Int
    len xs

fn element -> r : r~Int
    each [1, 5] 1                               # error E0450

# What the elements of a `Bytes` are added to is a `U8` too.
fn total bytes -> r : bytes~Bytes, r~Int
    let t = list.foldl (\sum b -> sum + b) 0 bytes  # error E0450
    t

fn total_ok bytes -> r : bytes~Bytes, r~Int
    list.foldl (\sum b -> sum + b) 0 bytes
