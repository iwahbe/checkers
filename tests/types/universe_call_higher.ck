module universe_call_higher

# A function whose result holds no type may call itself on a larger type
# each time around: what it returns is the same whatever the size.

record Any
    t~Type
    x~t

fn by_record n v -> r : n~Int, n >= 0, v~Any, r~Int
    decreasing n
    if n == 0 then 0 else 1 + by_record (n - 1) (Any Any v)

fn by_function n k -> r : n~Int, n >= 0, k~(Any -> Int), r~Int
    decreasing n
    if n == 0 then 0 else by_function (n - 1) (\v -> k (Any Int 0))

# Each calls the other.
fn ping n v -> r : n~Int, n >= 0, v~Any, r~Int
    decreasing n
    if n == 0 then 0 else pong (n - 1) (Any Any v)

fn pong n v -> r : n~Int, n >= 0, v~Any, r~Int
    decreasing n
    if n == 0 then 1 else ping (n - 1) (Any Any v)

partial fn by_partial n v -> r : n~Int, v~Any, r~Int
    if n == 0 then 0 else by_partial (n - 1) (Any Any v)

# So may a lemma.
lemma by_lemma n v : n~Int, n >= 0, v~Any
    ensures n >= 0
    proof
        decreasing n
        if n == 0
            auto
        else
            have by_lemma (n - 1) (Any Any v)
            auto

# A type may depend on what one returns.
let WRAPPED = Any Int 3

fn sized n -> r : n~Int, r~Type
    if n == 1 then Int else Bool

fn by_type x -> r : x~sized (by_record 1 WRAPPED), r~Int
    x + 1
