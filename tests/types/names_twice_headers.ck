module names_twice_headers

# A name given twice in a header: two parameters, a parameter and the result,
# two named preconditions, or one and a parameter. Nothing is reported of the
# uses, of the types given it, or of the recursion.

fn params x x -> r : x~Nat, x~String, x > 0, r~Nat
    if x == 0 then 0 else params (x - 1) x

fn untyped x x -> r : r~Int
    match x
        []        -> 0
        _ :: rest -> untyped rest rest

fn result x -> x : x~Int, x > 0
    x

fn conditions x -> r : x~Int, h: x > 0, h: x > 1, r~Int
    have h
    x

fn condition x -> r : x~Int, x: x > 0, r~Int
    have x
    x

lemma stated x x : x~Int
    ensures x == x

test tested x x -> ok : x~Int, ok~Bool, ok
    x == x

fn uses -> r : r~String
    have stated 1
    let a = params 1
    let b = params 1 "a"
    result (-1)

# Each later one is reported, with the first.
fn thrice x x x -> r : x~Int, r~Int
    x
