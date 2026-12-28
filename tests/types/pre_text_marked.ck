# A callee's precondition, quoted, names the declarations in it as the
# module resolves them.
module pre_text_marked

fn ok y -> r : y~Int, r~Bool
    y > 0

fn need y -> r : y~Int, ok y, r~Int
    y

fn use y -> r : y~Int, r~Int
    need y
