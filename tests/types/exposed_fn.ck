# What an exported function's signature names is exported too: its
# parameters' and result's types, refinements inside them, preconditions,
# postconditions and class clauses (E0374). A private function's signature
# may name anything.
module exposed_fn

record Hidden
    n~Int

fn secret x -> r : x~Int, r~Bool
    x > 0

class Sized a
    fn size x -> n : x~a, n~Nat

export fn by_param h -> r : h~Hidden, r~Int
    h.n

export fn by_result x -> r : x~Int, r~Hidden
    Hidden x

export fn by_refinement xs -> r : xs~List (h~Hidden, h.n > 0), r~Int
    0

export fn by_pre x -> r : x~Int, secret x, r~Int
    x

export fn by_post x -> r : x~Int, r~Int, secret r
    if secret x then x else 1

export fn by_clause x -> r : Sized a, x~a, r~Nat
    Sized.size x

fn private_may h -> r : h~Hidden, secret h.n, r~Hidden
    h

export abstract record Token
    id~Nat

export fn by_constructor x -> r : x~Nat, r~Token, r == Token x
    Token x

export fn by_field t -> r : t~Token, r~Nat, r == t.id
    t.id
