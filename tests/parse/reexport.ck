# `export import` and `internal import` re-export (§6 rule 12); a re-export
# is an import, so one after a declaration is E0103.
module m

export import a.b (x, Y)
export import a.b as c
internal import d (z)
import e

fn f -> n : n~Nat
    1

export import g (h)
