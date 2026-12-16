module quoted_local_clash

# A quoted text's local named as a declaration is: `level` in the
# invariant is the field, not the function.
fn level -> r : r~Int
    3

record Heading
    level~Int, 1 <= level

fn by_build -> r : r~Heading
    Heading 0
