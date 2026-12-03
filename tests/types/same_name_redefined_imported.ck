# A declaration another module defines again is labelled where that module
# defines it.
module same_name_redefined_imported

import same_name.redefined (A, Y)

fn imported -> r : r~A
    Y
