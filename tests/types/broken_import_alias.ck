# The name after `as` isn't written: it may be any.
module broken_import_alias

import broken_imports.shapes as

fn qualified x -> r : x~s.Shape, r~Int
    s.area x

fn unqualified -> r : r~Int
    area 1
