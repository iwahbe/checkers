# A module that imports `std.prelude` itself reaches its names through
# `prelude`, as through any module's name.
module prelude_qualified

import std.prelude

fn wrap x -> r : x~Int, r~Option Int
    prelude.pure x
