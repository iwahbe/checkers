# The package's interface: what the other modules declare, re-exported.
module api

export import shape (twice, Radius, size_of)
export import std.collection.list (map)
export import extra
internal import shape (hidden)

# One more than twice `n`.
export fn more n -> m : n~Nat, m~Nat
    twice n + 1
