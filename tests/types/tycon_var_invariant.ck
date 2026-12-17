module tycon_var_invariant

# Nothing declares how a type constructor parameter `m` uses its argument,
# so `m`'s arguments are invariant: a refinement there is neither weakened
# nor gained.

type Even = n~Int, n % 2 == 0
type Odd = n~Int, n % 2 == 1

fn weaken c -> d : c~m Even, d~m Int
    c                                           # error E0262

fn gain c -> d : c~m Int, d~m Even
    c                                           # error E0262

fn second c -> d : c~m Int Even, d~m Int Int
    c                                           # error E0262

fn deep c -> d : c~List (m Even), d~List (m Int)
    c                                           # error E0262

fn same c -> d : c~m Even, d~m Even
    c

fn joined c a b -> r : c~Bool, a~m Even, b~m Odd, r~m Even
    if c then a else b                          # error E0450: `b` is no `m Even`

fn both x y -> r : x~a, y~a, r~a
    x

fn decided a b -> r : a~m Even, b~m Odd, r~m Even
    both a b                                    # error E0450: `b` is no `m Even`

fn take c x -> r : c~m a, x~a, r~Int
    0

fn taken c -> r : c~m Even, r~Int
    take c 3                                    # error E0450: `3` is no `Even`
