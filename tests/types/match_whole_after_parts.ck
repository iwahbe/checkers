module match_whole_after_parts

# An arm that binds the whole value uses it once in that arm, whatever
# earlier arms did with its parts.

fn pair ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        [a, b] -> both a b
        other  -> all other

fn head ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        a :: rest ->
            a ()
            all rest
        other     -> all other

fn empty ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        []    -> ()
        other -> all other

# Its parts and the whole value, in one arm: the closure is called twice.
fn twice ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        [a]   ->
            a ()
            all ks
        other -> all other

# An arm that drops the whole value.
fn dropped ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        [a]   -> a ()
        _     -> ()

fn both a b -> r : a~own (Unit -> Unit), b~own (Unit -> Unit), r~Unit
    a ()
    b ()

fn all ks -> r : ks~List (own (Unit -> Unit)), r~Unit
    match ks
        []        -> ()
        f :: rest ->
            f ()
            all rest
