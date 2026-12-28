# An `internal` declaration that another module of the package imports is
# used there, even when that module isn't loaded: checked by itself, this
# module reports neither `twice` nor what only `twice` uses.
module internal_imported

internal fn twice x -> y : x~Int, y~Int
    add x x

fn add x y -> z : x~Int, y~Int, z~Int
    x + y

export fn one -> y : y~Int
    1
