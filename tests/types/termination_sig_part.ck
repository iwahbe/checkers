# A call a signature brings in is checked like a call in the body: at a
# strict part of a parameter, it is structurally smaller.
module termination_sig_part

enum Tree
    Leaf
    Node kids : kids~List Tree

fn size t -> r : t~Tree, r~Nat
    match t
        Leaf      -> 1
        Node kids -> sizes kids

fn sizes ts -> r : ts~List Tree, r~Nat
    match ts
        []        -> 0
        t :: rest -> at_least t (sizes rest)

fn at_least t n -> r : t~Tree, n~Nat, r~Nat, r >= size t
    n + size t

# At the parameter itself, it is not smaller.
fn count t -> r : t~Tree, r~Nat
    match t
        Leaf      -> 1
        Node kids -> counts t kids

fn counts t ts -> r : t~Tree, ts~List Tree, r~Nat
    at_least_count t 0

fn at_least_count t n -> r : t~Tree, n~Nat, r~Nat, r >= count t
    n + count t

# A value taken apart from what isn't a part of a parameter.
fn ping a -> r : a~Tree, r~Nat
    match twice a
        []     -> 0
        x :: _ -> above x a

fn twice a -> r : a~Tree, r~List Tree
    [a, a]

fn above x a -> r : x~Tree, a~Tree, r~Nat, r >= pong x a
    pong x a

fn pong c d -> r : c~Tree, d~Tree, r~Nat
    ping d

# Reported at a call in the body, the cycle through a signature.
fn tick a b -> r : a~Tree, b~List Tree, r~Nat
    match b
        []     -> 0
        x :: _ -> below x a

fn below x a -> r : x~Tree, a~Tree, r~Nat, r >= tock x a
    tock x a

fn tock c d -> r : c~Tree, d~Tree, r~Nat
    tick d []
