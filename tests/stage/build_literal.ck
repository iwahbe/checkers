module build_literal

# A literal of known values is known, at any type; a function that builds is
# copied for the type it builds, so no instance is left to call.

fn pair x -> r : Build s, x~Seq.Elem s, r~s
    [x, x]

export fn known -> r : r~Bytes
    0 :: pair 1

export fn unknown n -> r : n~Int, r~Array Int
    0 :: pair n
