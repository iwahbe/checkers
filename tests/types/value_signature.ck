module value_signature

# A function used as a value may be called with anything, so what its
# signature calls is called where it is used.
fn apply f n -> r : f~(Int -> Int), n~Int, r~Int
    f n

fn passed n -> r : n~Int, r~Int
    apply by_passed n

fn by_passed n -> r : n~Int, r~Int, passed n == passed n
    n

fn given_one n -> r : n~Int, r~Int
    apply (by_given_one 0) n

fn by_given_one m n -> r : m~Int, n~Int, r~Int, given_one n == given_one n
    n

fn in_let n -> r : n~Int, r~Int
    let f = by_let
    f n

fn by_let n -> r : n~Int, r~Int, in_let n == in_let n
    n

fn in_branch n -> r : n~Int, r~Int
    (if n == 0 then by_branch else by_branch) n

fn by_branch n -> r : n~Int, r~Int, in_branch n == in_branch n
    n

fn in_lambda n -> r : n~Int, r~Int
    apply (\x -> by_lambda x) n

fn by_lambda n -> r : n~Int, r~Int, in_lambda n == in_lambda n
    n

fn in_section n -> r : n~Int, r~Int
    apply (+ by_section 0) n

fn by_section n -> r : n~Int, r~Int, in_section n == in_section n
    n

fn returned n -> r : n~Int, r~Int
    (gives n) n

fn gives m -> f : m~Int, f~(Int -> Int)
    by_returned

fn by_returned n -> r : n~Int, r~Int, returned n == returned n
    n

record Held
    f~(Int -> Int)

fn stored n -> r : n~Int, r~Int
    let h = Held by_stored
    h.f n

fn by_stored n -> r : n~Int, r~Int, stored n == stored n
    n

# Given more arguments than its signature speaks of.
fn given_more n -> r : n~Int, r~Int
    by_more n n

fn by_more n -> f : n~Int, f~(Int -> Int), given_more n == given_more n
    \x -> x

# With no parameters, it is used by its name alone.
fn named n -> r : n~Int, r~Int
    by_name + n

fn by_name -> r : r~Int, named 0 == named 0
    0
