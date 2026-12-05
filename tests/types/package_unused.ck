# An `internal` declaration is no root: unless something reached from the
# exports uses it, it is unused. It has no documentation, so a link to one is
# W031.
module package_unused

# Calls [helper].
export fn used x -> y : x~Int, y~Int
    helper x

internal fn helper x -> y : x~Int, y~Int
    x

internal fn unused x -> y : x~Int, y~Int
    x
