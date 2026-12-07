# Within a package, `internal` is between `export` and private: an `export`
# signature can't name an `internal` declaration of another module, an
# `internal` one can, and neither can name a private one (E0374). Another
# package's exports, `std`'s, may be named by both.
module exposed_internal

import exposed_internal.shapes (Size, measure)

export fn by_type s -> r : s~Size, r~Int
    0

export fn by_pre x -> r : x~Int, measure x > 0, r~Int
    x

internal fn internal_ok s -> r : s~Size, measure 1 > 0, r~Int
    0

export fn std_ok xs -> r : xs~List Int, r~Option Int
    None

internal fn std_internal_ok xs -> r : xs~List Int, r~Option Int
    None
