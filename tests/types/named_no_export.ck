# A name a module doesn't export is no declaration of its name.
module named_no_export

import same_name.a (size)
import same_name.b

fn size -> r : r~Int
    0

fn f -> r : r~Int
    b.size
