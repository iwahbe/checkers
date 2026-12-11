module uses

# Within its package, a module of `internal` declarations is imported.
import internal_only

export fn one -> n : n~Nat
    internal_only.shared
