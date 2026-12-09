# A `forall` goal's variable hides a local of its name: the local is
# shown numbered, in the facts and the counterexample alike.
module counterexample_forall_hides

lemma whole x : x~Int, x > 0
    ensures forall x : x~Int, x > 1

# A `forall` in a positive place of the goal, under `and`.
lemma under_and x : x~Int, x > 0
    ensures x > 0 and forall x : x~Int, x > 1
