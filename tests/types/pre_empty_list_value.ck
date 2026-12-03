# A precondition holding `[]` is kept by the function as a value, on
# either side of `!=`.
module pre_empty_list_value

fn left xs -> r : xs~List Int, r~Int, [] != xs
    1

fn right xs -> r : xs~List Int, r~Int, xs != []
    1

fn by_left u -> r : u~Unit, r~Int
    let f = left
    f []

fn by_right u -> r : u~Unit, r~Int
    let f = right
    f []
