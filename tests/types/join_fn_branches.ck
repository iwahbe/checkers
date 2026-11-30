module join_fn_branches

# An `if` or `match` choosing between functions has their join's type: a
# function that may be either. A call owes each one's preconditions, under
# its branch's condition, whichever branch comes first.

fn inv x -> r : x~Int, x > 0, r~Int
    100 / x

fn plain x -> r : x~Int, r~Int
    x

fn by_let c -> r : c~Bool, r~Int
    let f = if c then plain else inv
    f 1

fn by_let_swapped c -> r : c~Bool, r~Int
    let f = if c then inv else plain
    f 1

fn direct c -> r : c~Bool, r~Int
    (if c then plain else inv) 1

fn direct_swapped c -> r : c~Bool, r~Int
    (if c then inv else plain) 1

# E0450: `inv 0` where `c` is false.
fn zero c -> r : c~Bool, r~Int
    let f = if c then plain else inv
    f 0

fn above x -> r : x~Int, x > 3, r~Int
    x

fn below x -> r : x~Int, x < 6, r~Int
    x

fn five c -> r : c~Bool, r~Int
    (if c then above else below) 5

# E0450: `above 2` where `c` is true.
fn two c -> r : c~Bool, r~Int
    (if c then above else below) 2

# E0450: `below 7` where `c` is false.
fn seven c -> r : c~Bool, r~Int
    (if c then above else below) 7

# Only `below` is called.
fn two_below c -> r : c~Bool, not c, r~Int
    (if c then above else below) 2

# An arm's condition outside it is which constructor `o` is.
fn by_match o -> r : o~Option Int, r~Int
    let f = match o
        Some _ -> above
        None   -> below
    f 5

# E0450: `above 2` where `o` is a `Some`.
fn by_match_two o -> r : o~Option Int, r~Int
    let f = match o
        Some _ -> above
        None   -> below
    f 2

# Only `below` is called.
fn by_match_none o -> r : o~Option Int, r~Int
    let f = match o
        Some _ -> above
        None   -> below
    if o == None then f 2 else 0

fn small x -> r : x~Int, r~Int, r < 10
    0

fn big x -> r : x~Int, r~Int, r > 20
    30

fn outside f -> r : f~(x~Int -> y~Int, y < 10 or y > 20), r~Int
    0

fn inside f -> r : f~(x~Int -> y~Int, y < 10), r~Int
    0

# Either postcondition holds of its result.
fn post c -> r : c~Bool, r~Int
    let f = if c then small else big
    outside f

# E0450: neither alone.
fn post_one c -> r : c~Bool, r~Int
    let f = if c then small else big
    inside f
