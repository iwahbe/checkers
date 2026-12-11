# A `+` mark on a type whose header has class clauses is checked against
# its fields at the right parameter: `Wrap` holds `v` where `Box`, marked
# `+v`, does, and `Sink`'s field takes a `v`, which `+v` can't promise.
module mark_header_clause

export abstract enum Box a +v : Ord a
    Box x : x~v

export abstract enum Wrap a +v : Ord a
    Wrap b : b~Box a v

export abstract enum Sink a +v : Ord a
    Sink f : f~(v -> Int)
