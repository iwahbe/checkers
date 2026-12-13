module seq_elem_refined

# A generic function whose sequence's elements must be `String`s takes a
# sequence of a refinement of `String`: its `t` is a `List String`, which a
# `List Name` is.

import std.string

type Name = s~String, len s > 0

type Names = xs~List Name, len xs > 0

export fn names xs -> r : xs~List Name, r~String
    string.join "," xs

export fn nonempty xs -> r : xs~Names, r~String
    string.join "," xs

export fn pair x y -> r : x~Name, y~Name, r~String
    string.join "," [x, y]
