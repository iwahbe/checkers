module closed_lemma_unproved_guard

# A guarded operation that may fail is an obligation (§13.3): unproved, the
# lemmas that would reach it are set aside rather than run into the
# runtime error, and the obligation is reported. (A lemma that does stop
# with a runtime error, E0261, is in stack_overflow.ck.)

fn steps n -> r : n~Nat, r~Nat
    n - 3

lemma steps_of_two
    ensures steps 2 == 0
lemma steps_of_five
    ensures steps 5 == 2
lemma steps_of_seven
    ensures steps 7 == 5
