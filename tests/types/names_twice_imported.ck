# A name given twice in an imported module is reported there, and nothing of
# its uses here.
module names_twice_imported

import names_twice.m (Rec, C, both, give)

fn made -> r : r~Rec
    Rec 1

fn read r -> n : r~Rec, n~Int
    match r
        Rec a -> a

instance C Int
    fn give x
        x

fn uses n -> r : n~Int, r~Int
    both n + give n
