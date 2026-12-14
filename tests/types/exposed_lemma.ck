# An exported lemma's statement names only exported declarations: its
# parameters' types, preconditions and `ensures` (E0374).
module exposed_lemma

fn double x -> r : x~Int, r~Int
    x + x

record Pair
    a~Int
    b~Int

export lemma by_ensures x : x~Int
    ensures double x == x + x

export lemma by_param p : p~Pair
    ensures p.a == p.a

export lemma by_pre x : x~Int, double x > 0
    ensures x != 0
