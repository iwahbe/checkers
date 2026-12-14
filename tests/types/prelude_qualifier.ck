# The prelude's names come without a qualifier: `prelude` names nothing
# here unless the module imports `std.prelude` itself.
module prelude_qualifier

fn twice x -> r : x~prelude.Int, r~Int
    x + x
