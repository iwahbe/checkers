# A text quoted from another module's declaration (a precondition, an
# invariant, a refinement alias's condition) names its declarations as
# that module does: here not this module's `ok`.
module quoted_text_clash

import quoted_home.conds (need, Box, Okay)

fn ok y -> r : y~Int, r~Bool
    y < 0

fn by_call y -> r : y~Int, r~Int
    need y

fn by_con y -> r : y~Int, r~Box
    Box y

fn by_alias y -> r : y~Int, r~Okay
    y
