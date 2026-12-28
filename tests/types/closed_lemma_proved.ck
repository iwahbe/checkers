module closed_lemma_proved

# A closed lemma whose statement can't run is proved, as any lemma is: a
# `forall`, `==` on functions, and a `ghost` field read, which compiled code
# doesn't have.

record Tagged
    n~Int
    tag~ghost Int

fn inc x -> r : x~Int, r~Int
    x + 1

fn plus_one x -> r : x~Int, r~Int
    1 + x

lemma all_naturals
    ensures forall n : n~Nat, n + 1 > 0

lemma same_function
    ensures inc == plus_one

lemma tag_kept
    ensures (Tagged 1 2).tag == 2

lemma tag_wrong
    ensures (Tagged 1 2).tag == 3
