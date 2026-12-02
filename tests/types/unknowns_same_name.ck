# Two unknowns in one message for parameters of the same name: the first
# is shown by the name, each other one with a number, and the note says
# which call each comes from.
module unknowns_same_name

fn nothing u -> r : u~Unit, r~Option a
    None

fn none u -> r : u~Unit, r~Option a
    None

fn empty u -> r : u~Unit, r~(Option a, Option b)
    (None, None)

fn numbered u -> r : u~Unit, r~Option a1
    None

# Two calls on one line: told apart by their columns.
fn twice u -> r : u~Unit, r~Int
    (nothing (), nothing ())

# On two lines.
fn by_let u -> r : u~Unit, r~Int
    let x = nothing ()
    let y = nothing ()
    (x, y)

# Two functions' parameters of one name.
fn two_functions u -> r : u~Unit, r~Int
    (nothing (), none ())

# Two unknowns from each call.
fn two_each u -> r : u~Unit, r~Int
    (empty (), empty ())

# A number another unknown's name has is skipped.
fn skip_taken u -> r : u~Unit, r~Int
    (nothing (), numbered (), nothing ())
