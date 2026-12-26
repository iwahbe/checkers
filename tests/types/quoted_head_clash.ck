module quoted_head_clash

# This module's own `List`, which an instance's head quoted from the
# standard library names too: that one is the standard library's.
record List
    n~Int

record Opaque
    n~Int

# The instance `<` on lists runs, `instance Ord (List a)`, needs `Ord Opaque`.
fn by_instance x y -> r : x~Opaque, y~Opaque, r~Bool
    [x] < [y]
