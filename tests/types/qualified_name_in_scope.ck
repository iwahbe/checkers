# A module's name before a name the module doesn't export, which is in
# scope without it: the help says so.
module qualified_name_in_scope

import std.collection.list

fn first_three xs -> r : xs~List Int, 3 <= len xs, r~List Int
    list.take 3 xs
