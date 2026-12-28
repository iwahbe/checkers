module quoted_text_names_clash

import quoted_home.refined (apply)

# This module's own `ok`, which the refinement in `apply`'s signature,
# quoted here, names too: that one is `quoted_home.refined`'s.
fn ok y -> r : y~Int, r~Bool
    y < 0

fn small x -> r : x~Int, x < 5, r~Int
    x

fn by_apply -> r : r~Int
    apply small
