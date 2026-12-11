# A name `std.core` declares but doesn't export, used bare: the prelude only
# re-exports `std.core`'s exports, and this module imports no module that
# declares the name, so it is simply unknown.
module private_prelude

fn by_name x y -> r : x~String, y~String, r~Bool
    string_le x y
