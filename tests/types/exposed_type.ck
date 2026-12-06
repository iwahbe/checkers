# An exported type that isn't abstract shows its fields and invariants, so
# what they name is exported too (E0374); an abstract one's may name
# anything. The class clauses on its parameters are shown either way.
module exposed_type

record Inner
    n~Int

fn positive x -> r : x~Int, r~Bool
    x > 0

class Weigh a
    fn weight x -> n : x~a, n~Nat

export record ByField
    inner~Inner

export enum ByConstructor
    Empty
    Holding i : i~Inner

export record ByInvariant
    n~Int, positive n

export record ByClause a : Weigh a
    item~a

export abstract record Sealed
    inner~Inner
    k~Int, positive k

export abstract record ByClauseAbstract a : Weigh a
    item~a

internal record ByFieldInternal
    inner~Inner
