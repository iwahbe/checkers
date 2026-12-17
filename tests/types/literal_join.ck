module literal_join

# A literal checked against a type whose parameter is still unknown (a
# call's argument): its parts decide the parameter together, as their join,
# whatever their order. So each of these checks, as the literal alone does.

fn list xs -> r : xs~List a, r~List a
    xs

fn pair p -> r : p~(a, a), r~(a, a)
    p

fn options xs -> r : xs~List (Option a), r~List (Option a)
    xs

fn elements n : n~Nat
    list [n % 2, 300]

fn cons_chain n : n~Nat
    list (n % 2 :: 300 :: [])

fn tuple_items n : n~Nat
    pair (n % 2, 300)

fn under_constructor n : n~Nat
    options [Some (n % 2), Some 300]

fn nested n : n~Nat
    list [(n % 2, 1), (300, 2)]

fn by_let n -> r : n~Nat, r~List Nat
    let xs = list [n % 2, 5 + n]
    xs

# The branches of an `if` too: an earlier branch's type doesn't decide a
# later one's, under a constructor either.
fn branches n c -> r : n~Nat, c~Bool, r~Option Nat
    let x = if c then Some (n % 2) else Some 300
    let y = if c then Some 300 else Some (n % 2)
    if c then x else y

fn by_name n c -> r : n~Nat, c~Bool, r~Option Nat
    let k = 300
    let x = if c then Some (n % 2) else Some k
    x

# A result type that fixes the parameter decides it first.
fn expected n -> r : n~Nat, r~List (k~Nat, k <= 1)
    list [n % 2, 300]
