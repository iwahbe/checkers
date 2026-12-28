# What a module re-exports to its package (`internal import`) is used by
# the package's modules that import it, even when they aren't loaded.
module internal_reexported

internal import internal_reexported.geometry (twice)

export fn one -> y : y~Int
    1
