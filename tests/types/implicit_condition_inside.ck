module implicit_condition_inside

# A refinement inside the type a use asks of a parameter not written.
record Tag ns : ns~List Int
    x~Int

record V ns : ns~List Nat
    x~Int

record Small ns : ns~List (n~Int, n < 5)
    x~Int

fn asked_first vs t -> r : vs~List (V ns), t~Tag ns, r~Int
    t.x

fn asked_last t vs -> r : vs~List (V ns), t~Tag ns, r~Int
    t.x

fn use_first t -> r : t~Tag [-1], r~Int
    asked_first [] t

fn use_last t -> r : t~Tag [-1], r~Int
    asked_last t []

fn fine t -> r : t~Tag [1], r~Int
    asked_first [] t + asked_last t []

fn neither_way v s -> r : v~V ns, s~Small ns, r~Int
    v.x

fn nor_the_other s v -> r : v~V ns, s~Small ns, r~Int
    v.x
