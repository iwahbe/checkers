module implicit_condition

# A parameter found, not written, is asked what its uses in the signature
# ask, whichever comes first.
record Tag n : n~Int
    x~Int

record V n : n~Nat
    x~Int

fn asked_first vs t -> r : vs~List (V n), t~Tag n, r~Int
    t.x

fn asked_last t vs -> r : vs~List (V n), t~Tag n, r~Int
    t.x

fn use_first t -> r : t~Tag (-1), r~Int
    asked_first [] t

fn use_last t -> r : t~Tag (-1), r~Int
    asked_last t []

fn use_partly t -> r : t~Tag (-1), r~Int
    let f = asked_last t
    f []

fn by_two vs us t -> r : vs~List (V n), us~List (Tag n), n < 5, t~Tag n, r~Int
    t.x

fn use_by_two t -> r : t~Tag 5, r~Int
    by_two [] [] t

fn in_result t -> r : t~Tag n, r~List (V n)
    []

fn use_in_result t -> r : t~Tag (-1), r~Bool
    in_result t == []

lemma at_least vs t
    : vs~List (V n), t~Tag n
    ensures n >= 0

fn use_lemma t -> r : t~Tag (-1), r~Int
    have at_least [] t
    1

enum Holds
    Held vs t : vs~List (V n), t~Tag n

fn use_constructor t -> r : t~Tag (-1), r~Holds
    Held [] t

fn fine t u -> r : t~Tag 1, u~Tag n, n >= 0, r~Int
    asked_first [] t + asked_last u []

fn again vs t k -> r : vs~List (V n), t~Tag n, k~Nat, r~Int
    if k == 0 then t.x else again [] t (k - 1)
